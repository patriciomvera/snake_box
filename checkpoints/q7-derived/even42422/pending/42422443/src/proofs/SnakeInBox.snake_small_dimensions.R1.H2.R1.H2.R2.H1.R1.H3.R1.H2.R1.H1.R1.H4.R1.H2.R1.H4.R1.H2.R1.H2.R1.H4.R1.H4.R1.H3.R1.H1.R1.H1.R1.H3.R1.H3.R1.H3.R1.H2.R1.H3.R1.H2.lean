import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s24567 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061830190) (lf 57349) (lf 57349)) (node (lf 132504104607889) (lf 1112497968739041288) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376104027) (lf 8560136023695180660784) (lf 6376104027) (lf 6376104027)) (lf 974951)) (node (node (lf 11879587985) (lf 16106487819) (lf 11879587985) (lf 11879587985)) (node (lf 33539064504349) (lf 1062957272185798724) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338081) (lf 9445732868219250393148) (lf 6510338081) (lf 6510338081)) (lf 115457138711704186634616894)) (node (node (lf 10478164998020239958042) (lf 1035953271707844708) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115557105825) (lf 8707745983091911983112) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870067985174806694) (lf 8707908159957497610334) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440927)) (node (node (lf 15369412777) (lf 131954818351128) (lf 15369412777) (lf 15369412777)) (node (lf 1679557) (lf 999883785980477466) (lf 1679557) (lf 1679557)) (lf 13503584176538449985582) (lf 3211609))) (node (node (node (lf 1122439) (lf 878300893584719896) (lf 1122439) (lf 1122439)) (node (lf 93696104730989123072213014) (lf 1112496870838009888) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 8781541988576371720240) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8389615675)) (node (node (lf 14295670941) (lf 878307492936286266) (lf 14295670941) (lf 14295670941)) (node (lf 106115557187741) (lf 129754385449040) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345474209) (lf 1071964470836330564) (lf 141302345474209) (lf 141302345474209)) (lf 70927023808577)) (node (node (lf 14832607389) (lf 1008889889079164952) (lf 14832607389) (lf 14832607389)) (node (lf 1859779) (lf 8707854069482969071624) (lf 1859779) (lf 1859779)) (lf 136904835915977) (lf 3244337)) (node (node (lf 26940786663433) (lf 1080987066340999196) (lf 26940786663433) (lf 26940786663433)) (node (lf 1958095) (lf 8707655924293503942688) (lf 1958095) (lf 1958095)) (lf 9372022478413690945710) (lf 3391845))) (node (node (node (lf 110510650499207) (lf 1008892084880957468) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825639449) (lf 1112496871911751728) (lf 3825639449) (lf 3825639449)) (node (lf 9298154428528259072156) (lf 8781695110963702595632) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889492573)) (node (node (lf 14429708439) (lf 1135014321366990912) (lf 14429708439) (lf 14429708439)) (node (lf 4362592287) (lf 7231844327605877866504) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418583777348) (lf 1071965570347958342) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 141304358772929)) (node (node (lf 14966841503) (lf 109964048859200) (lf 14966841503) (lf 14966841503)) (node (lf 7896134315035445444742) (lf 8781370839695903424538) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449976939) (lf 3522875)) (node (node (lf 1917114) (lf 9150422825756193669166) (lf 1917114) (lf 1917114)) (node (lf 121510330785989) (lf 8707745996286051516448) (lf 121510330785989) (lf 121510330785989)) (lf 2007251) (lf 3285391))) (node (node (node (lf 13691486352) (lf 1135014319085289502) (lf 13691486352) (lf 13691486352)) (node (lf 16711622809) (lf 1062952878165819452) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 8781541995173441486908) (lf 123710025162911) (lf 123710025162911)) (lf 141304224653533)) (node (node (lf 85232590957989897477251082) (lf 1117009268907638868) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17114325167) (lf 8781442887394336833544) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 1071977664975962192) (lf 16443547845) (lf 16443547845)) (lf 9482761497348356702400)) (node (node (lf 123705863954585) (lf 7084252369413516525592) (lf 123705863954585) (lf 123705863954585)) (node (lf 647179) (lf 8707709964190497603610) (lf 647179) (lf 647179)) (lf 1639370194860933164) (lf 3162439)) (node (node (lf 1450033) (lf 9150621006130030886998) (lf 1450033) (lf 1450033)) (node (lf 1108007568553853078) (lf 8191345248612301635616) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389566517) (lf 3416479)))) (node (node (node (node (lf 90119) (lf 13423370384) (lf 90119) (lf 90119)) (node (lf 417811) (lf 1112518859460280328) (lf 417811) (lf 417811)) (node (lf 14832853203) (lf 7305793455477668479024) (lf 14832853203) (lf 14832853203)) (lf 2023655)) (node (node (lf 1812127763) (lf 139651063988268) (lf 1812127763) (lf 1812127763)) (node (lf 35738221977645) (lf 1062958370958917683) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321745) (lf 9445795918614033694780) (lf 6510321745) (lf 6510321745)) (lf 141304358887615)) (node (node (lf 1286299) (lf 1144039662764933220) (lf 1286299) (lf 1286299)) (node (lf 9445602264933595545760) (lf 8117459179931387346952) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 66527500754985) (lf 3244321)) (node (node (lf 1867956) (lf 8264925057125391384604) (lf 1867956) (lf 1867956)) (node (lf 1695823) (lf 8707854079378573721626) (lf 1695823) (lf 1695823)) (lf 132507192090799) (lf 3195229))) (node (node (node (lf 1237127) (lf 963877532842246168) (lf 1237127) (lf 1237127)) (node (lf 1515671) (lf 87968916832288) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441811996) (lf 1062946276331094064) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16980599003)) (node (node (lf 116560313417874) (lf 131954483085370) (lf 116560313417874) (lf 116560313417874)) (node (lf 139100906021021) (lf 5903651732698609958920) (lf 139100906021021) (lf 139100906021021)) (node (lf 140752589668512) (lf 8707854102468317904964) (lf 140752589668512) (lf 140752589668512)) (lf 70926889394241)) (node (node (lf 52229017165851) (lf 1008898685172187176) (lf 52229017165851) (lf 52229017165851)) (node (lf 1459221259480481796) (lf 8707908112678497615880) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 132506789388457) (lf 3391797)) (node (node (lf 10920940896786378440712) (lf 963880282023968798) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 184724396580942) (lf 7305757417884556427296) (lf 184724396580942) (lf 184724396580942)) (lf 141303419363561) (lf 3424615))) (node (node (node (lf 110512261177481) (lf 1116999920441557020) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120705081) (lf 990890336124108848) (lf 8120705081) (lf 8120705081)) (node (lf 53332690034719) (lf 882808886426894396) (lf 53332690034719) (lf 53332690034719)) (lf 68726792364093)) (node (node (lf 18143619768329) (lf 123158724870155) (lf 18143619768329) (lf 18143619768329)) (node (lf 8523341883) (lf 8191075019440519381000) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681093) (lf 8707854103567829532742) (lf 130307497681093) (lf 130307497681093)) (lf 141304224686305)) (node (node (lf 35736342749213) (lf 16107765904) (lf 35736342749213) (lf 35736342749213)) (node (lf 128106595147973) (lf 792718202181648410) (lf 128106595147973) (lf 128106595147973)) (lf 16846266603) (lf 3350935)) (node (node (lf 61026184060967) (lf 9298167918430513791028) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832804037) (lf 8117459193125526880288) (lf 14832804037) (lf 14832804037)) (lf 2023603) (lf 3391859))) (node (node (node (lf 11745353873) (lf 109964250382376) (lf 11745353873) (lf 11745353873)) (node (lf 11585104751533025091634) (lf 1153057306910392380) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918371161194702) (lf 1044938474622943292) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664527037)) (node (node (lf 120409073885339) (lf 1035945575126450262) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356162593) (lf 846751502105542664) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365639) (lf 1071978764487606352) (lf 61029808365639) (lf 61029808365639)) (lf 3178761)) (node (node (lf 106113677893785) (lf 131951596240920) (lf 106113677893785) (lf 106113677893785)) (node (lf 1679555) (lf 882790194729222170) (lf 1679555) (lf 1679555)) (lf 132507057823949) (lf 3293511)) (node (node (lf 35737416605737) (lf 1144046261780856928) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167513) (lf 8707863089876363362336) (lf 5839167513) (lf 5839167513)) (lf 16980582645) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 126456924602470) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 720660610760835098) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 8560172052492199690288) (lf 16846151899) (lf 16846151899)) (lf 113643749955258445950943288)) (node (node (lf 10537345171) (lf 1116999921649516590) (lf 10537345171) (lf 10537345171)) (node (lf 68723570810925) (lf 1071965574978715718) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 8191246189211708604484) (lf 53332555735073) (lf 53332555735073)) (lf 9445881521099733975230)) (node (node (lf 14832345243) (lf 1144040762276560998) (lf 14832345243) (lf 14832345243)) (node (lf 1597507) (lf 9445624753240890982408) (lf 1597507) (lf 1597507)) (lf 1621361843598295080) (lf 3375401)) (node (node (lf 6912548903) (lf 8265006121918684200988) (lf 6912548903) (lf 6912548903)) (node (lf 6375989319) (lf 8781695098869074690074) (lf 6375989319) (lf 6375989319)) (lf 140203907735727) (lf 3342685))) (node (node (node (lf 13356032135) (lf 1116999920173121560) (lf 13356032135) (lf 13356032135)) (node (lf 1466519) (lf 1112516662047604768) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 8560280138883256778800) (lf 139103322218709) (lf 139103322218709)) (lf 17114816699)) (node (node (lf 5838675991) (lf 109964250579008) (lf 5838675991) (lf 5838675991)) (node (lf 139100905971869) (lf 7305604282303086018568) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 8781650085962545086532) (lf 15504023779) (lf 15504023779)) (lf 141304359002361)) (node (node (lf 10805829787) (lf 109963243552820) (lf 10805829787) (lf 10805829787)) (node (lf 954875284611965122) (lf 6936696432321592819738) (lf 954875284611965122) (lf 954875284611965122)) (lf 136905372803273) (lf 3359031)) (node (node (lf 15637815465) (lf 1008908577555300396) (lf 15637815465) (lf 15637815465)) (node (lf 14430150867) (lf 8707709967489032486944) (lf 14430150867) (lf 14430150867)) (lf 1085498367919587504) (lf 3178861))) (node (node (node (lf 900812294115631238) (lf 878294296917508126) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12416622761) (lf 1062947930162167856) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451359) (lf 8707746011679214305340) (lf 69825364451359) (lf 69825364451359)) (lf 114852565098911132447113276)) (node (node (lf 3825410057) (lf 16107765955) (lf 3825410057) (lf 3825410057)) (node (lf 12953575611) (lf 6936768480020026228744) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132933) (lf 8781650087062056714310) (lf 130307766132933) (lf 130307766132933)) (lf 141303956250817)) (node (node (lf 10625612834976808796184) (lf 1117015862554853472) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 127556839325892) (lf 8707655920994969059354) (lf 127556839325892) (lf 127556839325892)) (lf 1958123) (lf 3522881)) (node (node (lf 16040468655) (lf 1080987068756918336) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 8781541979780278698016) (lf 1761367) (lf 1761367)) (lf 1728691) (lf 3408249))) (node (node (node (lf 113261375783046) (lf 131954482937896) (lf 113261375783046) (lf 113261375783046)) (node (lf 16845873339) (lf 107764152664132) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918370892693662) (lf 8191345264005464424508) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513900345131196)) (node (node (lf 981886983818403986) (lf 1026943873429831776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 70922862567457) (lf 8707709954294892953608) (lf 70922862567457) (lf 70922862567457)) (node (lf 108203214782563847118569510) (lf 1071986461069115472) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3293449)) (node (node (lf 123708011454621) (lf 7896017195049270280216) (lf 123708011454621) (lf 123708011454621)) (node (lf 1794255) (lf 8781532969282489057306) (lf 1794255) (lf 1794255)) (lf 1135039063399416012) (lf 3260747)) (node (node (lf 1369129474381414440) (lf 792708304630841352) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8120967253) (lf 9445777888822361391136) (lf 8120967253) (lf 8120967253)) (lf 16980549861) (lf 3309953)))) (node (node (node (node (lf 4630585349) (lf 138551552508028) (lf 4630585349) (lf 4630585349)) (node (lf 1515701) (lf 806241101060374560) (lf 1515701) (lf 1515701)) (node (lf 1810525) (lf 891809488611885104) (lf 1810525) (lf 1810525)) (lf 1121531563521933496)) (node (node (lf 14295670931) (lf 954870335466537012) (lf 14295670931) (lf 14295670931)) (node (lf 95509714830349899919622172) (lf 1153057307581481030) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010214945) (lf 9445624786226239815748) (lf 70925010214945) (lf 70925010214945)) (lf 70927023841401)) (node (node (lf 14832378013) (lf 1135043458626453624) (lf 14832378013) (lf 14832378013)) (node (lf 811075) (lf 1062924286098538504) (lf 811075) (lf 811075)) (lf 128108608659625) (lf 3522857)) (node (node (lf 11745419399) (lf 9298023790048298139676) (lf 11745419399) (lf 11745419399)) (node (lf 16040714439) (lf 7305703374689027883040) (lf 16040714439) (lf 16040714439)) (lf 9372026984762366017710) (lf 3277151))) (node (node (node (lf 1188972292462395396) (lf 878307490923020316) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 2023591) (lf 1112492473865175088) (lf 2023591) (lf 2023591)) (node (lf 139103053717661) (lf 8707863098672456384560) (lf 139103053717661) (lf 139103053717661)) (lf 2072701)) (node (node (lf 10268893319) (lf 1026927930309902400) (lf 10268893319) (lf 10268893319)) (node (lf 1135011022429913244) (lf 8707556831907562078216) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 59930430971973) (lf 9445804930211334963268) (lf 59930430971973) (lf 59930430971973)) (lf 141304358969585)) (node (node (lf 10671579287) (lf 1116991673299042356) (lf 10671579287) (lf 10671579287)) (node (lf 56630687948871) (lf 8117288053041151606810) (lf 56630687948871) (lf 56630687948871)) (lf 9150666052579048063144) (lf 3522871)) (node (node (lf 8560118009301034123400) (lf 1135012667535654956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8043744303020015894674) (lf 882793493264105504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974965) (lf 3309933))) (node (node (node (lf 13758603409) (lf 1008913529518686238) (lf 13758603409) (lf 13758603409)) (node (lf 12953526425) (lf 103366106153020) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 8117459208518689669180) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139105067180221)) (node (node (lf 101715631349897) (lf 963886881576763476) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819325103) (lf 8117360100739585015816) (lf 12819325103) (lf 12819325103)) (node (lf 15638241477) (lf 9445804931310846591046) (lf 15638241477) (lf 15638241477)) (lf 9482770506747171700928)) (node (node (lf 10625756967207516209176) (lf 1135033559599251558) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 127556839309448) (lf 7305757414586021543962) (lf 127556839309448) (lf 127556839309448)) (lf 68726792478821) (lf 3227973)) (node (node (lf 16040583343) (lf 1144046259633373248) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631495) (lf 1044923081460154400) (lf 122609976631495) (lf 122609976631495)) (lf 8121131093) (lf 3539321))) (node (node (node (lf 1319057) (lf 107215269134380) (lf 1319057) (lf 1319057)) (node (lf 35738222026805) (lf 1044942877702815812) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 9445723861019995635772) (lf 53332690051153) (lf 53332690051153)) (lf 9445872510601273245884)) (node (node (lf 51129505521691) (lf 131956429316192) (lf 51129505521691) (lf 51129505521691)) (node (lf 96718788228421268288241712) (lf 882780299124572168) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266394310) (lf 9445732885811436437596) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277083)) (node (node (lf 123708011454609) (lf 7084387477402337886232) (lf 123708011454609) (lf 123708011454609)) (node (lf 1925339) (lf 8707755000186771390490) (lf 1925339) (lf 1925339)) (lf 69826438324327) (lf 3244369)) (node (node (lf 132504104607919) (lf 846775145363636232) (lf 132504104607919) (lf 132504104607919)) (node (lf 1549304248956272724) (lf 7305757426680649449520) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 16443547829) (lf 107212853870620))))) (node (node (node (node (node (lf 90117) (lf 107214464483380) (lf 90117) (lf 90117)) (node (lf 864788446912512144) (lf 74774777298952) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6241869851) (lf 8707709976285125509168) (lf 6241869851) (lf 6241869851)) (lf 974935)) (node (node (lf 10805715081) (lf 16106676268) (lf 10805715081) (lf 10805715081)) (node (lf 68723570860085) (lf 1112518863486812228) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 8707908141265799938108) (lf 70925010329681) (lf 70925010329681)) (lf 115457138711701987074490430)) (node (node (lf 10805813403) (lf 131956697751652) (lf 10805813403) (lf 10805813403)) (node (lf 141300197695649) (lf 8781532959386884407304) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908841) (lf 8781695136252470034526) (lf 1908841) (lf 1908841)) (lf 3490079)) (node (node (lf 1474728) (lf 1080987066072563736) (lf 1474728) (lf 1474728)) (node (lf 15906611405) (lf 1062934181703188506) (lf 15906611405) (lf 15906611405)) (lf 13503584176538181550126) (lf 3227993))) (node (node (node (lf 10134560903) (lf 878307490654584856) (lf 10134560903) (lf 10134560903)) (node (lf 1515699) (lf 1112497970349654048) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 9445624775231123537968) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8523833403)) (node (node (lf 98966516727954) (lf 109964250529850) (lf 98966516727954) (lf 98966516727954)) (node (lf 139101174472891) (lf 135805524607056) (lf 139101174472891) (lf 139101174472891)) (node (lf 140752589668572) (lf 1153029265336959044) (lf 140752589668572) (lf 140752589668572)) (lf 70927023611969)) (node (node (lf 1302559) (lf 810734804009386014) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 8781641045777941495816) (lf 1613893) (lf 1613893)) (lf 128108608430249) (lf 3260721)) (node (node (lf 31339370061833) (lf 1117024659453181980) (lf 31339370061833) (lf 31339370061833)) (node (lf 184724396580942) (lf 8781442900588476366880) (lf 184724396580942) (lf 184724396580942)) (lf 132507192107241) (lf 3457381))) (node (node (node (lf 110511187370119) (lf 1008913529384468508) (lf 110511187370119) (lf 110511187370119)) (node (lf 8120639541) (lf 891811144321777712) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 8781713125362212110384) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889492541)) (node (node (lf 14429642887) (lf 1144021520621748288) (lf 14429642887) (lf 14429642887)) (node (lf 8523358271) (lf 7305631303900850290696) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132963) (lf 1153030364848586822) (lf 130307766132963) (lf 130307766132963)) (lf 141304224751857)) (node (node (lf 8191210140627843104918) (lf 1116998270368809024) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 6936768489915630878746) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8255283307) (lf 3195197)) (node (node (lf 15704998062) (lf 8264979113515059462196) (lf 15704998062) (lf 15704998062)) (node (lf 14832804051) (lf 8781532972581023940640) (lf 14832804051) (lf 14832804051)) (lf 2007219) (lf 3309935))) (node (node (node (lf 1671324) (lf 1144021518340046878) (lf 1671324) (lf 1671324)) (node (lf 1531963) (lf 1062952874139287612) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 9445624781828193304636) (lf 140202833862815) (lf 140202833862815)) (lf 141304224653501)) (node (node (lf 85232590957988797898440714) (lf 1135023667417153620) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 17114325151) (lf 9445525674049088651272) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041039229124) (lf 1153042459476590672) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3318163)) (node (node (lf 106113677910161) (lf 900805697581842456) (lf 106113677910161) (lf 106113677910161)) (node (lf 876635) (lf 8781496940485470027802) (lf 876635) (lf 876635)) (lf 1639378441399517228) (lf 3211591)) (node (node (lf 26941189365801) (lf 1080989269927690336) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 8560280130087163756576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852564565) (lf 3539325)))) (node (node (node (node (lf 155655) (lf 123154966773771) (lf 155655) (lf 155655)) (node (lf 1482931) (lf 1112519958971924488) (lf 1482931) (lf 1482931)) (node (lf 16846135515) (lf 882802289357127728) (lf 16846135515) (lf 16846135515)) (lf 2023639)) (node (node (lf 1237139) (lf 878307492130979886) (lf 1237139) (lf 1237139)) (node (lf 68723839311925) (lf 1062958375723958342) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838173) (lf 9445804925813288452156) (lf 8657838173) (lf 8657838173)) (lf 141304358756543)) (node (node (lf 12684861595) (lf 131956831969382) (lf 12684861595) (lf 12684861595)) (node (lf 9445602264933595480224) (lf 8191246156226359771144) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 66527500738601) (lf 3277089)) (node (node (lf 15302295720) (lf 7084387479601361141788) (lf 15302295720) (lf 15302295720)) (node (lf 5436465223) (lf 8781641055673546145818) (lf 5436465223) (lf 5436465223)) (lf 140203907735783) (lf 3244381))) (node (node (node (lf 1368199) (lf 1008913529116033048) (lf 1368199) (lf 1368199)) (node (lf 2023609) (lf 135800424103968) (lf 2023609) (lf 2023609)) (node (lf 123709890978005) (lf 1071953475720052784) (lf 123709890978005) (lf 123709890978005)) (lf 16980598971)) (node (node (lf 116560313417880) (lf 1116999922454822970) (lf 116560313417880) (lf 116560313417880)) (node (lf 106115557138589) (lf 6493947543058389352456) (lf 106115557138589) (lf 106115557138589)) (node (lf 140752589652128) (lf 8781641078763290329156) (lf 140752589652128) (lf 140752589652128)) (lf 70926620958785)) (node (node (lf 10551960966121102983190) (lf 123154966773804) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 125907840344261) (lf 8781695088973470040072) (lf 125907840344261) (lf 125907840344261)) (lf 136904835899593) (lf 3424565)) (node (node (lf 11342766217) (lf 1117024659587399710) (lf 11342766217) (lf 11342766217)) (node (lf 184724396580942) (lf 846764696245076000) (lf 184724396580942) (lf 184724396580942)) (lf 141303419347177) (lf 3457383))) (node (node (node (lf 110512261243017) (lf 1134992876326379548) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639529) (lf 999897535378866224) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 8117450201319434911804) (lf 69825498701911) (lf 69825498701911)) (lf 114852675792889672658419804)) (node (node (lf 1677910025) (lf 123158725681248) (lf 1677910025) (lf 1677910025)) (node (lf 4228243487) (lf 8707583853505326350344) (lf 4228243487) (lf 4228243487)) (node (lf 15906676963) (lf 8781641079862801956934) (lf 15906676963) (lf 15906676963)) (lf 141304224686273)) (node (node (lf 35736342732825) (lf 1008923973939626070) (lf 35736342732825) (lf 35736342732825)) (node (lf 110514274869385) (lf 8117360110635189665818) (lf 110514274869385) (lf 110514274869385)) (lf 1941739) (lf 3375425)) (node (node (lf 11142328850567662002214) (lf 8265006138411358617658) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 8191246169420499304480) (lf 16443482325) (lf 16443482325)) (lf 2056419) (lf 3539315))) (node (node (node (lf 13892968593) (lf 963877533915988008) (lf 13892968593) (lf 13892968593)) (node (lf 94905178124558541550665754) (lf 891820483057057843) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265145767599913156766) (lf 1062952873400860732) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104664395965)) (node (node (lf 102815008776339) (lf 131955758227542) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222010417) (lf 8117414143935113560072) (lf 35738222010417) (lf 35738222010417)) (node (lf 61029808136231) (lf 1153043558988234832) (lf 61029808136231) (lf 61029808136231)) (lf 3211529)) (node (node (lf 123705863938201) (lf 7084360455804573614104) (lf 123705863938201) (lf 123705863938201)) (node (lf 1794253) (lf 8117450182627737239578) (lf 1794253) (lf 1794253)) (lf 9298240007368016167116) (lf 3162443)) (node (node (lf 1369121227842879528) (lf 1144050660901109880) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8120967255) (lf 8781650066171335786528) (lf 8120967255) (lf 8120967255)) (lf 16712114405) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 16107307075) (lf 1597575) (lf 1597575)) (node (lf 11363716799950966136882) (lf 1112477079225761818) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070875) (lf 8707746005082144538672) (lf 14967070875) (lf 14967070875)) (lf 1153058410315284712)) (node (node (lf 12147957907) (lf 1135014320159031342) (lf 12147957907) (lf 12147957907)) (node (lf 68723570810909) (lf 1112519963132674118) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313249) (lf 8560181070686570725444) (lf 70925010313249) (lf 70925010313249)) (lf 9445881518900173848766)) (node (node (lf 1319069) (lf 136355549569144) (lf 1319069) (lf 1319069)) (node (lf 565315) (lf 990866690986868744) (lf 565315) (lf 565315)) (lf 132506789404901) (lf 3408169)) (node (node (lf 6912598055) (lf 8486367050803601473564) (lf 6912598055) (lf 6912598055)) (node (lf 7449731143) (lf 8781713113267584204826) (lf 7449731143) (lf 7449731143)) (lf 140203773485287) (lf 3162463))) (node (node (node (lf 1122313) (lf 1135014318682636312) (lf 1122313) (lf 1122313)) (node (lf 1564839) (lf 1071944679626792992) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 8707854091473201627184) (lf 123709890928797) (lf 123709890928797)) (lf 16846250171)) (node (node (lf 2080563219) (lf 954870336271843392) (lf 2080563219) (lf 2080563219)) (node (lf 864795044787683484) (lf 693629114774667272) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1053968771944571074) (lf 9445732872617296904260) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 141304359002353)) (node (node (lf 10805829783) (lf 954862086713409588) (lf 10805829783) (lf 10805829783)) (node (lf 1026932878649893058) (lf 7231844337501482516506) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 136905372803241) (lf 3408183)) (node (node (lf 12416524425) (lf 109964048203820) (lf 12416524425) (lf 12416524425)) (node (lf 14698586323) (lf 8781496943784004911136) (lf 14698586323) (lf 14698586323)) (lf 1153054011731837104) (lf 3195245))) (node (node (node (lf 900812294652502150) (lf 878307491057238046) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12416622745) (lf 1153019922709741616) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418591) (lf 8781532987974186729532) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768237)) (node (node (lf 10268893321) (lf 136352865214584) (lf 10268893321) (lf 10268893321)) (node (lf 12953575599) (lf 7231916385199915925512) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 8707908146763358076998) (lf 15906709733) (lf 15906709733)) (lf 141303956119745)) (node (node (lf 10625756950164884652056) (lf 1117018061578109028) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 110514207752328) (lf 8781442897289941483546) (lf 110514207752328) (lf 110514207752328)) (lf 1925347) (lf 3547567)) (node (node (lf 16040468655) (lf 9298167925027583557696) (lf 16040468655) (lf 16040468655)) (node (lf 5839151175) (lf 9445624766435030515744) (lf 5839151175) (lf 5839151175)) (lf 9224480056518695862450) (lf 3424633))) (node (node (node (lf 113261375897744) (lf 1116999921246863400) (lf 113261375897744) (lf 113261375897744)) (node (lf 16845856923) (lf 135802840023108) (lf 16845856923) (lf 16845856923)) (node (lf 9371950412022486253726) (lf 8560280145480326545468) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513900345000124)) (node (node (lf 981886983952621714) (lf 1035951072684589152) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953509409) (lf 8781496930589865377800) (lf 35737953509409) (lf 35737953509409)) (node (lf 128108608643271) (lf 1153052355081388112) (lf 128108608643271) (lf 128108608643271)) (lf 3326217)) (node (node (lf 106113677861009) (lf 1080962876816392216) (lf 106113677861009) (lf 106113677861009)) (node (lf 1925327) (lf 891797393983979546) (lf 1925327) (lf 1925327)) (lf 1135037413930598604) (lf 3293515)) (node (node (lf 106114751783081) (lf 806241099449761800) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510256153) (lf 8781713116566119088160) (lf 6510256153) (lf 6510256153)) (lf 16980549845) (lf 13423370251)))) (node (node (node (node (lf 1105927) (lf 139651064135806) (lf 1105927) (lf 1105927)) (node (lf 1548469) (lf 882793492458659872) (lf 1548469) (lf 1548469)) (node (lf 68725987057749) (lf 8117459201921619902512) (lf 68725987057749) (lf 68725987057749)) (lf 1153058410315186360)) (node (node (lf 12147990681) (lf 131954483036212) (lf 12147990681) (lf 12147990681)) (node (lf 95509714816837451367415836) (lf 135804450734160) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 141302345490653) (lf 990899676335702084) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841377)) (node (node (lf 1548445) (lf 1144050657881211000) (lf 1548445) (lf 1548445)) (node (lf 1614019) (lf 1071931485487497224) (lf 1614019) (lf 1614019)) (lf 136905372803303) (lf 3440943)) (node (node (lf 15503581351) (lf 1008916278163537948) (lf 15503581351) (lf 15503581351)) (node (lf 1695943) (lf 792721500716531744) (lf 1695943) (lf 1695943)) (lf 8855513644349823500462) (lf 3318163))) (node (node (node (lf 1188972293469052934) (lf 109964250284060) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 9076653869361316282518) (lf 882802288551682096) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344076) (lf 8781650074967428808752) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889607277)) (node (node (lf 14429659287) (lf 1035935129564659776) (lf 14429659287) (lf 14429659287)) (node (lf 1135012671898681500) (lf 8781343808202534502408) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 64328745918533) (lf 990900775847329862) (lf 64328745918533) (lf 64328745918533)) (lf 141304358969537)) (node (node (lf 12819095707) (lf 1135006071808557108) (lf 12819095707) (lf 12819095707)) (node (lf 12027736550504854511682) (lf 8191075029336124031002) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8855486620552901755048) (lf 3359035)) (node (node (lf 1523886) (lf 131956428505132) (lf 1523886) (lf 1523886)) (node (lf 1744981) (lf 8117450185926272122912) (lf 1744981) (lf 1744981)) (lf 111830139851395718072385586) (lf 3162479))) (node (node (node (lf 1278096) (lf 131951999082526) (lf 1278096) (lf 1278096)) (node (lf 16711688377) (lf 135802303152188) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 8191246184813662093372) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139105067049149)) (node (node (lf 828750302635278472) (lf 1008922877850550356) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325087) (lf 8191147077034557440008) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079493) (lf 999920069864292432) (lf 134706081079493) (lf 134706081079493)) (lf 9482770506747171569856)) (node (node (lf 123705863954589) (lf 138554572406908) (lf 123705863954589) (lf 123705863954589)) (node (lf 647235) (lf 846761397710192666) (lf 647235) (lf 647235)) (lf 68726792478765) (lf 3260741)) (node (node (lf 1958063) (lf 131955758268502) (lf 1958063) (lf 1958063)) (node (lf 1108007568553951430) (lf 1062937480238071840) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121131061) (lf 3187075))) (node (node (node (lf 1450129) (lf 13422133259) (lf 1450129) (lf 1450129)) (node (lf 35738222026797) (lf 1112516664463523908) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051105) (lf 8560289152679581302844) (lf 53332690051105) (lf 53332690051105)) (lf 2089087)) (node (node (lf 51131384569883) (lf 1117015865977405536) (lf 51131384569883) (lf 51131384569883)) (node (lf 96718788228421268288241696) (lf 8117450172732132589576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266394278) (lf 8707908158857985982556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440925)) (node (node (lf 8264866511433774596240) (lf 8265006119719660945432) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1053962173398220994) (lf 8781541976481743814682) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 69826438291503) (lf 3260753)) (node (node (lf 106114751733905) (lf 1112492471180820488) (lf 106114751733905) (lf 106114751733905)) (node (lf 1549291054145634328) (lf 846773492338098224) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16443416757) (lf 107212988088350))))) (node (node (node (node (node (lf 155653) (lf 107214867136570) (lf 155653) (lf 155653)) (node (lf 434227) (lf 1112510063367127048) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 8781496952580097933360) (lf 6376087579) (lf 6376087579)) (lf 2040055)) (node (node (lf 11879456905) (lf 136352529055788) (lf 11879456905) (lf 11879456905)) (node (lf 68723570860077) (lf 990900781685899334) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 8781695117560772362300) (lf 53332689952801) (lf 53332689952801)) (lf 115457101795695841518534718)) (node (node (lf 10805813403) (lf 1117018065000661092) (lf 10805813403) (lf 10805813403)) (node (lf 7121298999747529801888) (lf 9445615746041636225032) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500755045) (lf 8781713156148537688168) (lf 66527500755045) (lf 66527500755045)) (lf 3178785)) (node (node (lf 1867944) (lf 8264852999531353325596) (lf 1867944) (lf 1867944)) (node (lf 1810637) (lf 1071941381092147226) (lf 1810637) (lf 1810637)) (lf 132507192090855) (lf 3277145))) (node (node (node (lf 11208302727) (lf 109964250251288) (lf 11208302727) (lf 11208302727)) (node (lf 1564857) (lf 87966299349024) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 990888681219424304) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114833147)) (node (node (lf 116558702772370) (lf 954870335869190202) (lf 116558702772370) (lf 116558702772370)) (node (lf 103916399665309) (lf 140749501890640) (lf 103916399665309) (lf 103916399665309)) (node (lf 123709958095008) (lf 8191345268403510935620) (lf 123709958095008) (lf 123709958095008)) (lf 70926889590881)) (node (node (lf 18144022454295) (lf 963857191340261406) (lf 18144022454295) (lf 18144022454295)) (node (lf 1459221260487139394) (lf 8707863076682223829000) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 136905372803301) (lf 3309873)) (node (node (lf 57727649128457) (lf 1135039057962696732) (lf 57727649128457) (lf 57727649128457)) (node (lf 184724396580942) (lf 9445525687243228184608) (lf 184724396580942) (lf 184724396580942)) (lf 141303419363565) (lf 3359079))) (node (node (node (lf 110512261111943) (lf 131951864864796) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362543145) (lf 98418102501424) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 9445795912016963928112) (lf 1826911) (lf 1826911)) (lf 70926889361469)) (node (node (lf 7895918115861830975622) (lf 116561655914580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341807) (lf 720650712538939400) (lf 4228341807) (lf 4228341807)) (node (lf 128108474425541) (lf 8191345269503022563398) (lf 128108474425541) (lf 128108474425541)) (lf 141304224751841)) (node (node (lf 1318945) (lf 116561655496788) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 7231916395095520575514) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040960235) (lf 3277117)) (node (node (lf 59927477755949) (lf 8265006135112823734324) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295916741) (lf 9445615759235775758368) (lf 14295916741) (lf 14295916741)) (lf 2056439) (lf 3482023))) (node (node (node (lf 10671497351) (lf 878304193193394216) (lf 10671497351) (lf 10671497351)) (node (lf 34638710399003) (lf 1112518862949941308) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245099679) (lf 990895278289190972) (lf 122610245099679) (lf 122610245099679)) (lf 141304224522429)) (node (node (lf 85232590957989897410068490) (lf 1008923970718318603) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 7231970428395444469768) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1044957166320730192) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 123705863954577) (lf 1080949682676662296) (lf 123705863954577) (lf 123705863954577)) (node (lf 12175328519692063621130) (lf 9445579727140221845530) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1639378441399468076) (lf 3227975)) (node (node (lf 35737416622125) (lf 1117024664016584800) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510272597) (lf 8707854082677108604960) (lf 6510272597) (lf 6510272597)) (lf 7852564533) (lf 3359103)))) (node (node (node (node (lf 548871) (lf 123154966773827) (lf 548871) (lf 548871)) (node (lf 1532083) (lf 720660606197432346) (lf 1532083) (lf 1532083)) (node (lf 14832853147) (lf 8117450194722365145136) (lf 14832853147) (lf 14832853147)) (lf 2039929)) (node (node (lf 1269907) (lf 109964250431534) (lf 1269907) (lf 1269907)) (node (lf 68723839311917) (lf 1062958371697426502) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321697) (lf 891820483728162884) (lf 6510321697) (lf 6510321697)) (lf 9445881521099734106334)) (node (node (lf 14832345243) (lf 1117019164512288870) (lf 14832345243) (lf 14832345243)) (node (lf 9445602264933327044768) (lf 8707754990291166740488) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1621353597059760168) (lf 3293473)) (node (node (lf 1368103) (lf 7822284264148849655836) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 8707863086577828479002) (lf 6376005711) (lf 6376005711)) (lf 132507192058031) (lf 3277149))) (node (node (node (lf 1630343) (lf 1035935126880305176) (lf 1630343) (lf 1630343)) (node (lf 1564851) (lf 1112510064977739808) (lf 1564851) (lf 1564851)) (node (lf 123709890977949) (lf 1153018270220681264) (lf 123709890977949) (lf 123709890977949)) (lf 17114816747)) (node (node (lf 1237015) (lf 1135014320964337722) (lf 1237015) (lf 1237015)) (node (lf 139101174472885) (lf 6936669400828223897608) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 8560289157077627813956) (lf 6913040483) (lf 6913040483)) (lf 14167680482238421467200)) (node (node (lf 86441664369572614550798358) (lf 16107307052) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125908377215173) (lf 8781713103371979554824) (lf 125908377215173) (lf 125908377215173)) (lf 136904835899561) (lf 3473717)) (node (node (lf 15637749927) (lf 1080987067146305576) (lf 15637749927) (lf 15637749927)) (node (lf 22549364817) (lf 8117414157129253093408) (lf 22549364817) (lf 22549364817)) (lf 132507057856689) (lf 3539303))) (node (node (node (lf 756688309946753158) (lf 1135014318951071772) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8120639513) (lf 1112511165563125808) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 8191237177614407335996) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792889672658419772)) (node (node (lf 31338296188937) (lf 125357748936804) (lf 31338296188937) (lf 31338296188937)) (node (lf 8523341871) (lf 8781370829800298774536) (lf 8523341871) (lf 8523341871)) (node (lf 15369789637) (lf 9445723866517553774662) (lf 15369789637) (lf 15369789637)) (lf 141304224555201)) (node (node (lf 53330676293661) (lf 1026943870007279712) (lf 53330676293661) (lf 53330676293661)) (node (lf 128106595147913) (lf 8191147086930162090010) (lf 128106595147913) (lf 128106595147913)) (lf 16040943843) (lf 3408193)) (node (node (lf 1360147564766552102) (lf 9298167921729048674362) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 16443416773) (lf 8560181050895361425440) (lf 16443416773) (lf 16443416773)) (lf 2056403) (lf 3252619))) (node (node (node (lf 95668115996806) (lf 1008913530189774888) (lf 95668115996806) (lf 95668115996806)) (node (lf 12819341499) (lf 891820486345408580) (lf 12819341499) (lf 12819341499)) (node (lf 9371954918371161194654) (lf 1071960072789819452) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139104127525053)) (node (node (lf 120409073901723) (lf 1117010368419266646) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738221944865) (lf 8191201120230085984264) (lf 35738221944865) (lf 35738221944865)) (node (lf 108203214782563847118798886) (lf 1062977062656868432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227913)) (node (node (lf 106113677893777) (lf 900818891721572376) (lf 106113677893777) (lf 106113677893777)) (node (lf 1925325) (lf 8191237158922709663770) (lf 1925325) (lf 1925325)) (lf 1135039063399416036) (lf 3195211)) (node (node (lf 1369129474381430828) (lf 1112473779482869768) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6510272537) (lf 8707908125872637149216) (lf 6510272537) (lf 6510272537)) (lf 16712114389) (lf 3539327)))) (node (node (node (node (lf 1597587) (lf 16107724944) (lf 1597587) (lf 1597587)) (node (lf 1387172460663054386) (lf 806241100657721370) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14698569883) (lf 8781532981377116962864) (lf 14698569883) (lf 14698569883)) (lf 9445854497302812360888)) (node (node (lf 12147990675) (lf 878307492533633076) (lf 12147990675) (lf 12147990675)) (node (lf 68723570745373) (lf 1153030368271532102) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838161) (lf 8707755023276515573828) (lf 8657838161) (lf 8657838161)) (lf 9408965512754617893054)) (node (node (lf 14832378013) (lf 138554572824700) (lf 14832378013) (lf 14832378013)) (node (lf 581699) (lf 999873890375827464) (lf 581699) (lf 581699)) (lf 136904835916005) (lf 3424553)) (node (node (lf 11745435815) (lf 1080969474154692636) (lf 11745435815) (lf 11745435815)) (node (lf 7449862223) (lf 6936768493214165762080) (lf 7449862223) (lf 7449862223)) (lf 140203773452463) (lf 3211615))) (node (node (node (lf 9740061028098481635332) (lf 878294296783290396) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564823) (lf 1071944680231256096) (lf 1564823) (lf 1564823)) (node (lf 139103322218701) (lf 8781641067768174051376) (lf 139103322218701) (lf 139103322218701)) (lf 16846119099)) (node (node (lf 5838725143) (lf 963877535526600768) (lf 5838725143) (lf 5838725143)) (node (lf 1135012671898730676) (lf 8191047997842755108872) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1876069) (lf 8707908145663846449220) (lf 1876069) (lf 1876069)) (lf 141304359002337)) (node (node (lf 12819112095) (lf 963869285968166964) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276964839618) (lf 7305631313796454940698) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132506789159081) (lf 3424567)) (node (node (lf 15637881001) (lf 1008911876090232876) (lf 15637881001) (lf 15637881001)) (node (lf 14430134419) (lf 9445579730438756728864) (lf 14430134419) (lf 14430134419)) (lf 1153054011731804336) (lf 3244397))) (node (node (node (lf 900812294652559497) (lf 109964250300446) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622837) (lf 1112496872717058108) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186958) (lf 9445615774628938547260) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224768221)) (node (node (lf 10805780617) (lf 138551888470140) (lf 10805780617) (lf 10805780617)) (node (lf 12953575583) (lf 7305703361494888349704) (lf 12953575583) (lf 12953575583)) (node (lf 134705812644037) (lf 8781713137456840015942) (lf 134705812644037) (lf 134705812644037)) (lf 141303419248833)) (node (node (lf 10625756967207516225564) (lf 131956831551590) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1044945627757707400) (lf 9445525683944693301274) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2056427) (lf 3178821)) (node (node (lf 1433767) (lf 1117024661869101120) (lf 1433767) (lf 1433767)) (node (lf 6376054855) (lf 990879885126402080) (lf 6376054855) (lf 6376054855)) (lf 8389599349) (lf 3449251))) (node (node (node (lf 113261375897734) (lf 1135014319756378152) (lf 113261375897734) (lf 113261375897734)) (node (lf 9224227824150620029082) (lf 990899682174271556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 8707854098070271393852) (lf 1843297) (lf 1843297)) (lf 9445872513899808129212)) (node (node (lf 1286173) (lf 131956428505099) (lf 1286173) (lf 1286173)) (node (lf 70922862469153) (lf 9445579717244617195528) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777095) (lf 8707863122861712195676) (lf 131407277777095) (lf 131407277777095)) (lf 3162395)) (node (node (lf 123705863905425) (lf 9150395792063801491480) (lf 123705863905425) (lf 123705863905425)) (node (lf 1794243) (lf 8117459189826991996954) (lf 1794243) (lf 1794243)) (lf 1135039063399366860) (lf 3178833)) (node (node (lf 132503030849705) (lf 792708309194244104) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120868889) (lf 9445804910420125663264) (lf 8120868889) (lf 8120868889)) (lf 16980549813) (lf 123158389325835)))) (node (node (node (node (lf 4764803079) (lf 878287699444989976) (lf 4764803079) (lf 4764803079)) (node (lf 16443220149) (lf 882803943993278496) (lf 16443220149) (lf 16443220149)) (node (lf 68725987057693) (lf 8191246178216592326704) (lf 68725987057693) (lf 68725987057693)) (lf 2056315)) (node (node (lf 14295474329) (lf 1116999922052169780) (lf 14295474329) (lf 14295474329)) (node (lf 95509714830349899516968988) (lf 122057803939920) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025212065) (lf 999906875724660804) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841345)) (node (node (lf 1810589) (lf 1144052856904466556) (lf 1810589) (lf 1810589)) (node (lf 1630403) (lf 8191345235418162102280) (lf 1630403) (lf 1630403)) (lf 132506789404873) (lf 3178801)) (node (node (lf 1035923583082487942) (lf 131954818383900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16040845519) (lf 8117360113933724549152) (lf 16040845519) (lf 16040845519)) (lf 9372026984762365821102) (lf 3514795))) (node (node (node (lf 1188972293469052932) (lf 954870333855924252) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4362543157) (lf 882803945067020336) (lf 4362543157) (lf 4362543157)) (node (lf 8265136760400524181660) (lf 9445732861622180626480) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 68727732019293)) (node (node (lf 10671546515) (lf 131954483134528) (lf 10671546515) (lf 10671546515)) (node (lf 4362592315) (lf 6493974564656153624584) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418583777378) (lf 999907975236288582) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304358904033)) (node (node (lf 14966579355) (lf 1144013271063314484) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512300269574) (lf 8560009910810986151962) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9150666052579047833768) (lf 3440955)) (node (node (lf 1917102) (lf 131956831207468) (lf 1917102) (lf 1917102)) (node (lf 6241820741) (lf 8191237162221244547104) (lf 6241820741) (lf 6241820741)) (lf 2023669) (lf 3211631))) (node (node (node (lf 13691486352) (lf 131954482855966) (lf 13691486352) (lf 13691486352)) (node (lf 12416524441) (lf 1112516663926652988) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195679) (lf 8560181066288524214332) (lf 123710025195679) (lf 123710025195679)) (lf 141304224719085)) (node (node (lf 32437673631771) (lf 1035944475614822484) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 8560081958509419560968) (lf 17114325179) (lf 17114325179)) (node (lf 16443613413) (lf 1044956066809086032) (lf 16443613413) (lf 16443613413)) (lf 9482770506746634698944)) (node (node (lf 88521357598865) (lf 139654084034686) (lf 88521357598865) (lf 88521357598865)) (node (lf 745551) (lf 8191201130125690634266) (lf 745551) (lf 745551)) (lf 68726792429613) (lf 3293509)) (node (node (lf 16040452263) (lf 131956429357152) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 1071944679627030560) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389566565) (lf 3219847))) (node (node (node (lf 10805715081) (lf 13423370284) (lf 10805715081) (lf 10805715081)) (node (lf 68723839311931) (lf 1062957271447273523) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338129) (lf 8707863105269526151228) (lf 6510338129) (lf 6510338129)) (lf 70927023726687)) (node (node (lf 51131384602653) (lf 1135030264486920288) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115691323553) (lf 8191237149027105013768) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076843046387410583718) (lf 8781695135152958406748) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490077)) (node (node (lf 8265006124671624773776) (lf 9298023787849274884120) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14832738501) (lf 9445624763136495632410) (lf 14832738501) (lf 14832738501)) (lf 13503584176538450182222) (lf 3293521)) (node (node (lf 132504104607913) (lf 882780301741817864) (lf 132504104607913) (lf 132504104607913)) (node (lf 1549304248956272664) (lf 8117414165925346115632) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 991351) (lf 107213659177000))))) (node (node (node (node (node (lf 548869) (lf 107215269789760) (lf 548869) (lf 548869)) (node (lf 483379) (lf 1112516660436992008) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 9445579739234849751088) (lf 14967087323) (lf 14967087323)) (lf 2089207)) (node (node (lf 1204243) (lf 138551552344108) (lf 1204243) (lf 1204243)) (node (lf 68723570860061) (lf 1112510067527876678) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 9445777904215524180028) (lf 70925010329633) (lf 70925010329633)) (lf 141304358887647)) (node (node (lf 121506840682651) (lf 1135032463510175844) (lf 121506840682651) (lf 121506840682651)) (node (lf 9445602264933595545776) (lf 891787498379329544) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 57731273498665) (lf 3211553)) (node (node (lf 15302295720) (lf 1008892084880769052) (lf 15302295720) (lf 15302295720)) (node (lf 1941709) (lf 1153006175592775706) (lf 1941709) (lf 1941709)) (lf 140203907735787) (lf 3178845))) (node (node (node (lf 13355786375) (lf 954870333587488792) (lf 13355786375) (lf 13355786375)) (node (lf 1515687) (lf 98417028759584) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 999895880608383024) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16980599019)) (node (node (lf 116560313385106) (lf 1008913531397734458) (lf 116560313385106) (lf 116560313385106)) (node (lf 139100906021045) (lf 140754065293392) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564941984) (lf 8560280149878373056580) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889590849)) (node (node (lf 34636831121435) (lf 864783497096069160) (lf 34636831121435) (lf 34636831121435)) (node (lf 1459212463387459588) (lf 8781650052977196253192) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 132506789388489) (lf 3375413)) (node (node (lf 10920940896786848227366) (lf 900818892124225566) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 22549241934) (lf 7231970441589584003104) (lf 22549241934) (lf 22549241934)) (lf 132507192107185) (lf 3408231))) (node (node (node (lf 110511187435657) (lf 131954482839580) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362543129) (lf 135801497845808) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701915) (lf 7305793462074738245692) (lf 69825498701915) (lf 69825498701915)) (lf 68727329366109)) (node (node (lf 1253401) (lf 117661167542358) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 8117288043145546956808) (lf 4228341791) (lf 4228341791)) (node (lf 15638241507) (lf 8560280150977884684358) (lf 15638241507) (lf 15638241507)) (lf 141304224751809)) (node (node (lf 18144022470681) (lf 123158725263456) (lf 18144022470681) (lf 18144022470681)) (node (lf 8486466157489704943750) (lf 7305703371390492999706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906726115) (lf 3309885)) (node (node (lf 1433647) (lf 954873084245606452) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 891800692518862880) (lf 134705007206597) (lf 134705007206597)) (lf 2023651) (lf 3359091))) (node (node (node (lf 11745239175) (lf 878307491728326696) (lf 11745239175) (lf 11745239175)) (node (lf 67624059232283) (lf 1153024870713393212) (lf 67624059232283) (lf 67624059232283)) (node (lf 140202699579551) (lf 999902477678149692) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527069)) (node (node (lf 102815008792731) (lf 1008923977362178134) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356260913) (lf 7305757404690416893960) (lf 35738356260913) (lf 35738356260913)) (node (lf 61029942616135) (lf 1062971565098647632) (lf 61029942616135) (lf 61029942616135)) (lf 3383707)) (node (node (lf 123708011454623) (lf 6641539518842936737816) (lf 123708011454623) (lf 123708011454623)) (node (lf 1695949) (lf 7305793443383040573466) (lf 1695949) (lf 1695949)) (lf 139104396091621) (lf 3260743)) (node (node (lf 35737416622121) (lf 1135039062526099552) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885333) (lf 8781641058972081029152) (lf 8120885333) (lf 8120885333)) (lf 7852433461) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 123158389719136) (lf 548883) (lf 548883)) (node (lf 1466515) (lf 806232304564568090) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 8191237171017337569328) (lf 14967070931) (lf 14967070931)) (lf 8658034793)) (node (node (lf 1728659) (lf 1008913530592428078) (lf 1728659) (lf 1728659)) (node (lf 68723839311901) (lf 1112518863621029958) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313297) (lf 8117459212916736180292) (lf 70925010313297) (lf 70925010313297)) (lf 9445881521099734106302)) (node (node (lf 12684861595) (lf 1135033563021803622) (lf 12684861595) (lf 12684861595)) (node (lf 9445602263833815416992) (lf 8781541966586139164680) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1621361843598311464) (lf 3326241)) (node (node (lf 3154452519) (lf 7896071240443822080028) (lf 3154452519) (lf 3154452519)) (node (lf 7449747535) (lf 8707908122574102265882) (lf 7449747535) (lf 7449747535)) (lf 140203907735759) (lf 3293533))) (node (node (node (lf 13355901063) (lf 131954482806808) (lf 13355901063) (lf 13355901063)) (node (lf 1466535) (lf 1112511164489383968) (lf 1466535) (lf 1466535)) (node (lf 139103053766813) (lf 8191345257408394657840) (lf 139103053766813) (lf 139103053766813)) (lf 17114816731)) (node (node (lf 2080579607) (lf 1144021520219095098) (lf 2080579607) (lf 2080579607)) (node (lf 139101174472861) (lf 7231817306008113594376) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181492323) (lf 8707863109667572662340) (lf 7181492323) (lf 7181492323)) (lf 14167680482238421270592)) (node (node (lf 10551960982613844549654) (lf 864790094165835828) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8412670172896167502018) (lf 6493974574551758274586) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108474212521) (lf 3522869)) (node (node (lf 11879653513) (lf 1008905279020367916) (lf 11879653513) (lf 11879653513)) (node (lf 5839167571) (lf 8191201133424225517600) (lf 5839167571) (lf 5839167571)) (lf 141303419314353) (lf 3309929))) (node (node (node (lf 900803498022609030) (lf 1144021518205829148) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12953526453) (lf 1112516663121346608) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 8560172059089269456956) (lf 69825364451415) (lf 69825364451415)) (lf 114852675792889672658288700)) (node (node (lf 2214797321) (lf 126457260564582) (lf 2214797321) (lf 2214797321)) (node (lf 8523341855) (lf 9445453616455050592264) (lf 8523341855) (lf 8523341855)) (node (lf 134706081112293) (lf 8707863110767084290118) (lf 134706081112293) (lf 134706081112293)) (lf 141303956250849)) (node (node (lf 53330676293657) (lf 131956428898400) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595131529) (lf 8560081968405024210970) (lf 128106595131529) (lf 128106595131529)) (lf 16846282987) (lf 3440961)) (node (node (lf 1450159) (lf 131954818678848) (lf 1450159) (lf 1450159)) (node (lf 1098999269653364932) (lf 8707755003485306273824) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056371) (lf 3375481))) (node (node (node (lf 113260302041222) (lf 1035935127954047016) (lf 113260302041222) (lf 113260302041222)) (node (lf 12685107355) (lf 1112497972765573188) (lf 12685107355) (lf 12685107355)) (node (lf 9371954918371161129118) (lf 1153024867290447932) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513900345131228)) (node (node (lf 981871590655615122) (lf 1135024766928781398) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 70922862567473) (lf 8560136001704948105224) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214755541699262988326) (lf 1153049056546455632) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260681)) (node (node (lf 123705863938193) (lf 7822230218754297856024) (lf 123705863938193) (lf 123705863938193)) (node (lf 1695939) (lf 8707745992987516633114) (lf 1695939) (lf 1695939)) (lf 1080994218402152652) (lf 3244363)) (node (node (lf 1369129474381430824) (lf 1112477078017802248) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8120885273) (lf 8781695102167609573408) (lf 8120885273) (lf 8120885273)) (lf 16712114357) (lf 3211649)))) (node (node (node (node (lf 13020315782) (lf 136352529252472) (lf 13020315782) (lf 13020315782)) (node (lf 12685090997) (lf 1112496870435356698) (lf 12685090997) (lf 12685090997)) (node (lf 16846119067) (lf 9445615768031868780592) (lf 16846119067) (lf 16846119067)) (lf 1153058410315284664)) (node (node (lf 14295474323) (lf 109964250480692) (lf 14295474323) (lf 14295474323)) (node (lf 95509714830349899919687724) (lf 1153030364848906310) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6510223393) (lf 8781541999571487998020) (lf 6510223393) (lf 6510223393)) (lf 2105473)) (node (node (lf 12684894365) (lf 139654084452478) (lf 12684894365) (lf 12684894365)) (node (lf 680003) (lf 1044909887320621064) (lf 680003) (lf 680003)) (lf 128108608659657) (lf 3457321)) (node (node (lf 15503532199) (lf 9150449837458353291292) (lf 15503532199) (lf 15503532199)) (node (lf 14966972615) (lf 7231916398394055458848) (lf 14966972615) (lf 14966972615)) (lf 9372026984762366017742) (lf 3244383))) (node (node (node (lf 1188963496369373188) (lf 878300893853155356) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2023615) (lf 846775148047990832) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 9445723854422925869104) (lf 139103322218653) (lf 139103322218653)) (lf 9372081034554964132026)) (node (node (lf 10671562903) (lf 1008913531800387648) (lf 10671562903) (lf 10671562903)) (node (lf 9298023808194401697948) (lf 8559982879317617229832) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930162520133) (lf 8781713136357328388164) (lf 59930162520133) (lf 59930162520133)) (lf 141304359002305)) (node (node (lf 14966595743) (lf 131953476108340) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 720660608143589402) (lf 1630279) (lf 1630279)) (lf 136904835670185) (lf 3473719)) (node (node (lf 15637749897) (lf 131954280759340) (lf 15637749897) (lf 15637749897)) (node (lf 14698569875) (lf 7305793446681575456800) (lf 14698569875) (lf 14698569875)) (lf 1153054011597586608) (lf 3260781))) (node (node (node (lf 221195) (lf 963877533244899358) (lf 221195) (lf 221195)) (node (lf 12953526441) (lf 1112497972228702268) (lf 12953526441) (lf 12953526441)) (node (lf 105784551419033653416149022) (lf 891816085681651772) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139105067180253)) (node (node (lf 12416393353) (lf 139651400097918) (lf 12416393353) (lf 12416393353)) (node (lf 17114341567) (lf 792708306576998408) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 9445795924111591833670) (lf 16443580645) (lf 16443580645)) (lf 9482770506747171700960)) (node (node (lf 10625756967207516225560) (lf 1117019161089736806) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 127556839325832) (lf 7231970438291049119770) (lf 127556839325832) (lf 127556839325832)) (lf 1941613) (lf 3195205)) (node (node (lf 1564847) (lf 1135039060378615872) (lf 1564847) (lf 1564847)) (node (lf 5839052823) (lf 999887084515360800) (lf 5839052823) (lf 5839052823)) (lf 8121131109) (lf 3473785))) (node (node (node (lf 1187977) (lf 1144021519011135528) (lf 1187977) (lf 1187977)) (node (lf 1548349) (lf 1112510067393658948) (lf 1548349) (lf 1548349)) (node (lf 6510338141) (lf 8781641074365243818044) (lf 6510338141) (lf 6510338141)) (lf 9335178535360133824700)) (node (node (lf 33537319477275) (lf 131956428505155) (lf 33537319477275) (lf 33537319477275)) (node (lf 96716463925156082222497824) (lf 7305793433487435923464) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108608413863) (lf 8781650099156684619868) (lf 128108608413863) (lf 128108608413863)) (lf 3195163)) (node (node (lf 123708011454617) (lf 9371756720948718764056) (lf 123708011454617) (lf 123708011454617)) (node (lf 1925315) (lf 8191246166121964421146) (lf 1925315) (lf 1925315)) (lf 1957999) (lf 3211601)) (node (node (lf 106114751783057) (lf 1112485874110955528) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120967193) (lf 7231970450385677025328) (lf 8120967193) (lf 8120967193)) (lf 16443547861) (lf 107212585435160)))) (node (node (node (node (lf 4764917767) (lf 878294296514854936) (lf 4764917767) (lf 4764917767)) (node (lf 2007221) (lf 882793495881351200) (lf 2007221) (lf 2007221)) (node (lf 68725718556701) (lf 8707755012281399296048) (lf 68725718556701) (lf 68725718556701)) (lf 8523849851)) (node (node (lf 14295670937) (lf 1135014320561684532) (lf 14295670937) (lf 14295670937)) (node (lf 106115557187765) (lf 135804584968272) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345490593) (lf 1062957271447371844) (lf 141302345490593) (lf 141302345490593)) (lf 70927023808609)) (node (node (lf 14832607389) (lf 810731505474502680) (lf 14832607389) (lf 14832607389)) (node (lf 1728707) (lf 8560280116893024223240) (lf 1728707) (lf 1728707)) (lf 132506789404841) (lf 3211569)) (node (node (lf 1384489) (lf 1080981568782778396) (lf 1384489) (lf 1384489)) (node (lf 1827023) (lf 8191147090228696973344) (lf 1827023) (lf 1827023)) (lf 9372026984762097385646) (lf 3375461))) (node (node (node (lf 84122371432583) (lf 963877533110681628) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825639465) (lf 882802291974373424) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811278492) (lf 8707908134668730171440) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 68727732019261)) (node (node (lf 14429642899) (lf 1116999922857476160) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 6936696422425988169736) (lf 4362592303) (lf 4362592303)) (node (lf 13134568226422340206660) (lf 1062958370958999622) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 141304358904001)) (node (node (lf 14966579351) (lf 109963646206010) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 8707583863400931000346) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1925227) (lf 3506491)) (node (node (lf 15704998062) (lf 138554572242988) (lf 15704998062) (lf 15704998062)) (node (lf 7852499029) (lf 8560172043696106668064) (lf 7852499029) (lf 7852499029)) (lf 2056437) (lf 3260783))) (node (node (node (lf 1671312) (lf 1116999920575774750) (lf 1671312) (lf 1671312)) (node (lf 16711622825) (lf 1062952873400696883) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 8707755018878469062716) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719069)) (node (node (lf 85232590831888008332066826) (lf 131955624009812) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819226783) (lf 8707655911099364409352) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 1062970465587003472) (lf 15906676933) (lf 15906676933)) (lf 9482770504547611443392)) (node (node (lf 106113677910169) (lf 1144052853481914492) (lf 106113677910169) (lf 106113677910169)) (node (lf 876623) (lf 8560136011600552755226) (lf 876623) (lf 876623)) (lf 1639378441399517284) (lf 3342661)) (node (node (lf 16040583343) (lf 1080987070233313366) (lf 16040583343) (lf 16040583343)) (node (lf 1108003719927611542) (lf 1153009474127659040) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389566549) (lf 3391869))) (node (node (node (lf 11879456905) (lf 123158389325868) (lf 11879456905) (lf 11879456905)) (node (lf 33539064504365) (lf 1062957276212330564) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838175) (lf 8781650081564498575420) (lf 8657838175) (lf 8657838175)) (lf 115457138711704186634747966)) (node (node (lf 1279055281669775386) (lf 1144037463741677664) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 141300197744801) (lf 8560172030501967134728) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266164902) (lf 8781713149551467921500) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359007)) (node (node (lf 8265006124671624741008) (lf 1008916277895102488) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15906480325) (lf 990876586591518746) (lf 15906480325) (lf 15906480325)) (lf 13503516619794991923246) (lf 3342673)) (node (node (lf 132503030800529) (lf 891787500996575240) (lf 132503030800529) (lf 132503030800529)) (node (lf 1794139) (lf 8191201142220318539824) (lf 1794139) (lf 1794139)) (lf 1040503) (lf 9664225324))))))
set_option maxRecDepth 524288 in
private def p24567 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3854343846f06f238626eeccc90922377270cc2ed07120d743d987b70fba1f0438f878d03da07c40e381a50b3a16a46638e17892237c270ac38f1c020d7c23a8ddd0ac6384e3d987dd197137766ee8cc89c230e3c1af835d19aa332c2b18e0f892203f4706c7b71a5a1092345cd7905da0e3c70089b907120d7c1c284070d16336466b85630f661f7438f81ed038e382e03a80131c1315441bd468b8712101c65982ed06be3814343868b19aa2a442b187b30fba1c7c0f681f1038e067c03a802b005208ec703c219030535e61c78e0113720e341c48bd3179e37545e58bd10d0e1ecc3da87b70fba1f343e087770eb21e346bc846f08ea0eb26bcc389071a2f2c1c78bd10d0e38145e48a2306ba0dd41b5837908262cd407d84270776076c03a859d0b4200ac2d48bcd1af234c419a8bb696232c2c5878b111c07101c3438e029c0b101c701c49b08dd38067008dfd18c138060e28dff99aa37f60ed8dfb8aa206f26fccdf3158537de24783ac9bdf1ecc3ee8dee9beb12641d64df3804201dc0374df181fa10926f7c499197137b618d838109b20cca33cc08d0cf137ae010807d00dd26e61af89b90ac637a63d987dd0eee12524dcc9b91bae33242478ddc9373317c17789b90d2e07841858bcf1bcf12644da4de58532378e1318de18aa2070a24ac495075926e662f838d199e1a5c0f084751bba332424e830b13722f3a6eecc5f071a333c6ee80f501f62de46efc08d082603ba6eec35d084a1e343e0877b0759376e3a4877f075926e623a82ef1bb610dc4dc4ddb870a0e2402e8077161a033c1d6877d0efe1e6c3a487250e1e07b40ac81c701ee01d45bc80110cf13766631868718c1374e1af8ccf1ba6316a6ebc38500f204626eac35f179e2ea46e9c1c50ac537462c785b29b8b0eb40f88dbb9b7a1df265cc777075932ce305860708e532661b681d503791e3e1c084950f1d074e0e980708f1f32643c7838d071e32e46598dbb092e2f126ddc02d06ce04dc6e24c9989121e3c1c58dbb092a32626ddc78f07160df424a8ccc8e5f04dc09e8b348557029415580a68df31f0437c40b381c2038c059872f025d1e3e1c2878f08ea0dac1b383811b761a1c23781371b9f12246e6c49717753706343846e8f1f0e046e043038ac611c43c742ff85fe0c0c11d4dcb86d23726107801697c3122424b8be09b8f13d41a483429b8b076c03a4dc1870a37026e1c1db196137061c6838b192200b41c78cb106ce32942488bbd00f236fe0ed80709b7b1e6c3924dbb871e122465547918efe1e4467cc3a506ba108a245c47f091611f42448cf8891711fc671847719d511fe23f84950916336a6dcc38700c536de1be83c9066134ae1c18d2a9b6b04cc09a823a9b67064427647b989220eb2238c79b0f7111b61c0806286e311c41b8846c8b1f163c2c3837a9b6302fc1ee4d758c0e0b746ba46918c0e1a426d7c08d002d36b63ab87769b5709540514da985ae0c1a6a0c6051a81369e3e686ec8c37181412d85310c35360e302861a8fcb360c3f24da58fba1eca692c6051a4935de6bb82129b4709846924d9b8a66366a6d0c2d70d7e0c32135c20701ba09aa6cfc20704d536763f387e49b37181412f86149b3308d41864d9782da0c2a3abc7dd0ead354e6a983289a8314dc6a04d9587620f7a6c9c7930fb61dd26c8c7d50e551cee3f3873a8a3f147c6c64d8f84a206e26c6c19709f9130e26185d29ae7181412f8d729b17181429686149b1318146b94d47840e0b1c06e85fd049a02bc6a34d878a5206226c2c25705ae07f41834d47825a1cbe1108d470e011b96372872e842708141094d838fce1f3a38bc7c50e2d1f4e3ea87d29b03149c2db47d18c4a19c2394c7290fa135fe3ee87069afb17d433947518dca1d423d5c7c50f5535ee30285eb1af2089c30a47c78c0a17bc12a86148dcf1b9c3e385ba9af312c427e4d778e9a1ca63f087289aeb18c434847318dce1cc411047158faa1c523d2c7e70f4935ce2f486149ae3173c11d4d6f8c4a174a6b6c20d0c0e18c42e94d6b858a35a63108269840e09a26b3c7a50fce1c426b2c6250d1d358e2a581bc8cf3103407746758cf216fc33a4d618c1602ec1d883dc9a6f17cc33b430f8c0a34da185c30f044a0c2a6afc115079210f26aec08d01dd046608c805c9ab717dc2714d5984ba06e23d7c11300b91b8e37187ae9aaf0e1c02f4d559a5e34c46a9c7b51aa31f343ac4d4f84660c1a6a6c385023a01726a5c25b0c351e063ab87dd0f01072e0e582211a931c6c6a3c7d50e690d0e18e83429a8b18146a04d438702017a6a0c25f0c3534fe2df85cd079d34f605d80da9a77097c30c4d3984c2186a69bc2610c3134d60cd84b109f534ce2f586129a2b01bc0388051009e030416f825d1a2934c618984b900320ca2697c4b90ac134b63e0878c9a57152c1bd4d298a8a0dea693c01d007134962f486169a4709641864d218fc21f223b0c7db0ec1347e11087270fce1cc268ec1b700a1345e17186251a2d346e3ed86f48837106c2ef864e9a330af4103827b04d1345e30384630d6a1a42048c091002d345630481970475344e16e863104e934461d080749a1f0e0419945958c0e1654686c19b0a01342e0cb84fa9a1302ec1ee49e18c02180c4f049c1857a0afc4e0402f805e0d1a683c23d04f20be2276c4ad09d9) (q (ReplayFast.packedGroup 6 0x11bc1b8840f17922a1c1ef8497019e08a411a80bb060a25ea221cdd7070a0e340d18639152a2f2c1768b7d0246110c5bb8111081a10fc23a8cd902ae033c5858dff80ee3532221c38501ee04746a68077088611d46edce1519b3376c3874b7d871a2f2c5be8b77022219e25bec38d071237cc58582ed070a18e407b811d08862a6623a80cf075a05643bf899b8e921c3a221c44307920d4c24b899a952b0e3c0d186391c1604f409f8a950c8637fa54ac407070a07841c48cd91c3e0c2c5e98a9515322df417680f71c470474220883907960f0c710c54d06f5387e203849b0d0e10ec2348d958c1636522a6c54f0a9a174a705c1a30c720e3c70f864319aa101c7054e1f880e387c705c3850712076c7054e1f871e3366203838519b2126c70ec11d087d386e00d80369b8304dc6e04e198c8619146644e17997e192465d4e1585da0552707c3c9088537e668981c29beb093c1824cbd99a233041ca8cbc99a30e3c1c68cd09bdf04740314de9880e380c3e8846e9bab069401c4dd3870a04626e0c49f1b81357e1be8d5e96e70c842e949b99372158a01ac0c700692a360828a8d00b9257e460837a8fe3096418241a38fe2068c62b47f192be068c1c487f100f2374c0988b7301f6353465d4dd381ea01e46eb806f1976004407d805d16e62a361b580ee8fe3068c546895f0fe2048c09b813106c20d7c1ae8cbf197a2dcc2b183950f6237e466047f18346257c6eb8a8d00f20d7c1ae8cbf0fe232ec2b182e50f6e1f043c6842508ea05f2544c2e503d9257e0d18c5712be068c5468a89178e0bb407e80f701ea0d7c65e8cbf1bd232ec6ea8563011a374a3f8ca8d0fe1374e20687b30f6e048c07887dd0f82098c3838745052e084405180c70902055a4afc1a318ae374c0d1895f027a37a65e380f716e5257e6e980f50346257c07b80fd1bab2dcc33c8cba9ba7068c62b8a8983462a344af82ed15112a360e28cbe9513068c3f8c35f0fe226e63d987b70fba1f0438f874503da0a640e382630375257e0d18bc692b304f433c47f18ac632fa3f5c7c10e891d0e00c83268e5f0eec05280c7006d13c606380a2834713c4091838d071e068c09b813119a2316c6e98b770f621f6c37a836106ba01e439580e101f63534662472383b637820d1c4f102460e3c700838d0346316c62f8ba9027a04fc5ac835f0ac61edc3e0878d0f661f743bb870714ae0e3c630838d18b60e2439180f918b2099c6fa8c628e47295c1c78c61071a316c1c4872318b2099c631849905ea0552133c68704cd1c8e1ae84910849099e2038385023a126c21e8b1108d1068e1c78e01071a0e240d18bcb1ba60bb43d987dd0e3e07b40e3826716161a16010872e84cf068c1c68bcb1ba61edc3e0878d12b2331417687b30fba1c1c2788123070a099c2dcc0f500c5099e0678150834713c4091838f1c020d7c09e89b912be1c8c6ea81a301ee2de45be8def0ac5068e176835f03462de45be856309321edc0aa82658f821c2a0d1c2ed06c20d7c1ae81a30ac61ec43d987db0fba1bd438f80e103da098c0e38de083470bb41c6838f06c20d7466b8a8d151212640aa87070e1a1f743cd86f70e861c943f880e101be0a740f681f10d5e09941338089031e068c34287eb0b7137564af872317a637a46ea495f871e38042788123027a26e470a82ed1c1e03dc4af4e0f87120d7c5bc8ab10ac6008403b87b300e21f740e3871f03d9257e1c4835f12be158c7078b0c92bf0bb44af4e15871e38042788123027a26e41c48ac31c1f00840ed872f80ee01c2391c38f1c0213c4091813d13721a1c391872f05da0e3c700838906be383c2b18cc91af2256438f8e118fba1e22707c5511c311cbe1c78e0109e2048c09e89b906c20d746ea872f17921ec407d8df98fb61bd46f1c0e10e57076c6f1472389e204f41c78e01024626e4343838906c20d7c1ae872b0ac637545bc82ed01ee35e438f87230fba1f0437b87430e16379606f829d02a2021c10880c7023a028a6bcc1ed03e2071c0d28cd30b522dee2a8859c8e570e143438389080e126c234860b027e048c3d887b30f6e1f6c3ee87c10e0e1c7c3a28d7905da07b40f8818f03462dec0a88299053a032410382c50e3716e43ea871b039916e639a872b044216e410a4d798dea182c203813f02460d841ae872f03b6378c0708b7b81ea10f4588c3c307bd2a5e3a28a9183b637924dcc38f06be33545e88b7b0ac60bb407b895f8f661f74383849702a925661ae8e1689e30e3c70089b9071a0e241af84f118b6318c62f8c6114ae37642b18e030f6e31643e0878d12be2ea424f895892bf0e3462d835d0922109407a80f91bbe2d624acc46f06e2103c03c806f0d1700a41ef44f18d160e3c1c6838909e22a4466887a980f21a0e0ed807289e30e3c1c68e011372375c0f0838906be336466b8a970cea158c03c87b300e6256c3ee81c70b6e16342c8871f0a0625644af81ed03d6064427882c30d061ea43f5c7d50fd52a461c7868b0712127c03c806f00e600ac01481db15262a4417f817d822605f2345c38f1c0226e41c6838906be0d746f9868b1bf22c3458885631c1e2c22345c38d1af21a2c6e987b30fba1ddc6eec49707591a2e6bc838f1c0226e41af835d0d1637742b187b70f821e347088e17199938461af838f1c0237742b18e110712) (ReplayFast.packedGroup 6 0x1abc33d8473085608443958296887719e45c343398cf22e12133c17f039a0b540f0830b085a0bb4203838507260e2c1c482670876118408e8839132a263c1bd83390b0a264a21dc2ed080e078418583851966047441c899506f637442c4854f08e601d401483df0b820ec43388440885b101c1c2847507260e2c1c4836106be0d745ed8bdf17ba071432182ef0ac61ec43d987b70fb61f743e086f50e3e1fbc3a286af0cf61cac14c829701ea08442168123027a2cdc072808701521544218895e885b084407a8a2b080e11cc215c1ed038e01d40088029162202a216ac17f039a0e141c8838b0936339c2dc838b0722126c5eb82ed153e0e4c674847503c210ec16a8539081210b421583db132a26344c786cf07ce265a16ac49b0daa1b4c16a8305045209640a183e10222267c4b283ef134514e624d8a9f153a0e2408e85390d92265229cc3851c4510ee17681c507220e2c1c2838906be37cc58a801d019e0564383870d0e161f743cd87c10f661c94377856103da00dc25a81c7003201d464e80131515099e67985b30c86265421b89d6839b05fc133838507220e2c1af81cd19d6339c32182ef038a158c3db87c10e8a16e41c8839307162a4467441cd87260e2c0e6835b9bfa33c20e6c407070a0784185838b07120d7c1ad81c5039a0bb421d85630f661ed43ee87cd0e3e1d6429c813d0b2603d407b843d1a9a0eec1e4807716d21d0c559459385da0e140f08389136e16cc08e8999107210f41bd85f30a9e19c229cc1e10e1e11bc03a80131ba226da21dc385078718e470e41cd838a101c0f0830b07260e2c1c4835f17be2f7432182ef0ac61ec43d987b50f6e1f6c3ee87cd0f821bd438f87ef0eb21d140e68123027a2cdc1c58a29070a0e241ad81f103da071c044868501ea2b1421e83bb07921d0c5dc41cd880e0e146f9846f158a19ec356860d080e11bc0f881ed033e06940e38bd900ea004c1bd858f0b26275c29c85f11bd102260c7839306c20d7414c829d040e08fc16280df0112073217fc31b069e36da133c17f07260e441c5838904ce2a846738cf11c06050409e83850e42195413a8722839b08846a481cc84cf05fc344838506be07142b187b70f821d143d987dd0e3e0e441c5838904ce2a7454f8bd70876197c32a82ff01ea03dc5c0840d087a0f0c542ca850ba50bfe176829d04220bb40f8819f0305099e1af81c50ac61edc3e087450f661f7438387b10fb61bd41c9838b0712101c17f8ccd19aa1a1c7018469027e182c1334cd585da0e241b0835d19aa048c09e8b8501ee379266ace050d661adc4db4ccd87260e2c1c48a2b17ba380c09f82668d1318e40bf82ff08770e2c1c883850876327408e8e0e88770e2c1c88bd708760e1466c82ed072633a40e281e107120d7c6668379081a076c3428b151aaa047467285a90b3a1a240a18229060a265221dc38b07220e1454f8a9d072633a40e283891be62c5466b8c9d08760de420681db19aa16a43768ce49aa712d42b04cd5953a335266bc39107160e246f98b15072633a40e2835f19ae35542d48ce499b303d407b843f081a2e0266bc39107160e2454e839319d233341bc840d03b633566fc859c999b0e1470e41df8d0e077a5acc7c10ddd1256246842286e3033c00041a382521204067815282ff05fc62f81a318ae0e3c1c68e0118b6125462c864118c60dc423a849f17522d645bd8c47070233325bdc35d077a0eb452bc4230d1738443bb437182fe315c1c7838d18b6317c0d1849518b219046ec8c6318c2380452b863907122dec03c81371b8201bc1b8840f0d152dee62c838d18b60e3c63081e107122ea424881df0b5231745bd8c4707022d64666cccd0fba1ddc3dc4ccd86360d7c1ae87b30f12158421184b507760cd25acc0f501f22d645bec13d1bbd2dee1af8e131a5d26ce3d987dd0eed077e36e86d704b60c140a081df08de0de42ce470f838e07b224ac17f18ae0e3462d838f18c2380462f81a30c7207841c4835f080e0e146eb8ba916f611d424d8c6306160bd44db89b306360dec2c785890d0a2b9c24a80cf0eee1de43bf87dd0f9a1d243d987830e1e15840ab84b502460cd423983bb07a20fea4d9cc5707120eb43be879b0e4a07b40e3868506a626ca5bdcba9070a07843908c6306160bd46f347219c0604fc70f46ed834a00f617680cf03e21c843e686ed000300f4000803a96ef08d41824b759a5e12e46a94a8b87920cd221dc31b151610ea54ac3c9151f0c6c19a4a8b878e0f047104a8792d60a0c4bc4a858642154c1bd497b8aaa154c2e9417f834605fc2218e168db704440314443870a37ba17fc385080e38720bfc1a307120e3c1c68443152a25ec70c863900f204dc039806f005600a417f8649151e2a2c66a817f19ad0bfe09b8a85150e332c666817f85fe077c24f86870db605fc130823a952b33143248cce92f7068c2218e19071e38041c4897b024604f454a8bcf1992335466b82ed092203f434381db1c2a1a143868b0d0f361c946bc4a958c922f245ba80f7092e376a4bdc1a3088638641c78e01071237cc4bd8bcf1992335466b8b0d05da1a1c54a8cd30b520e2454cc1db16f52a560d281f11b761ee24bdc38f071219246658ccd17922c2434382ed12f62dd4209846f153203d46ae497b97920bb41c78ccb0d0e07841c480f71532))) (q (ReplayFast.packedGroup 6 0x1f6e1cd802d00dd1f5618e80168f9b008468a47cb89122dea3e2c38b074d1f060a38d468f7718046d944ed8c0213b2277c60109dd0c9e1898326864b0c4c192432986260ca2308c5fd0c211a062ff86808cff17fc33f40e580ae0392071c05701c5038602b80e086770c5419d433f862a0cfa06fc05701bd08561028214867b0c5419e479d857a341a356c79d0d591e8e1d08a988f3b0e2c66847538732371a3a0c7530e811c663a987188e6b1f5439a476d8fba1db237ec79d0df91e863e287a280771f8401d479b8fc21f7a3c9c7e10f411bfe3f386fe8e8f1e6c3a347858f821e123c1c7cd0f051d963e687648e6f1f6c39b47738fb61eea3b8c7db0f2516ee3e585ba86cb1dc41b2476f8ede0d923b6c76d06c91dae3b983648e6f1dac1b242218e6e088239ac7350441268e3028da28c371b4430d499f8c12363228fc6090a3d0ed61da8db0932f181c6b2499584be362a4c9c5151af5263e35f8d84931b181469c495f8c0a34ca4acc6051a951fbe3028d3a8f93182469a4347863a0d1a017c31d005d1a36303868c8d2b181c34a468f8c0e1a3a1dcc31f0771186630286188c2b181430a46138c0a184a198c31b06611a4e30386928c2f181430b44fd8c1213f23e1c6091a191406304850089f3182427c47bf8c12342a27dc60909f513fe30484fe868b0c741a24341863a0d02259c32109650cbe18d832e8f67182c68443db8c160f6a1f1c60b07c50f7630583dc87c3182c1f0433586360cd20eec3a103b91ea62fe89e08f330c6c687478d8102073c098807306e606f23c4c58108b21efc3acc7c10f311d263ab86ea866b0df41e384e106691d161cc837a8d5f102c35747438f361f0a262c4c509aa174a199c31b06ae0cca39cc1cf037606f41b9855504ea01ca399c67d0b01074e1d081d28e5718ac0e0402580460092392c0831ba50096012823a8e4315042c0471d9ace069a38dc3e9006d1c3e18d8db68de71d24379411986fa0462386c48307511c2e2a881d183a206f2382c64908491c0e067848d02b11bde00e817c8deb08842dd8d210e65077601581dd00e11bb612c80a2827304e411d46af8812174a356ccbd07220e4c674468984421d4c39c46838fba1bda33cc67901f603f459b467997aa03dc5bf465f82b2164e6bf87888b132d643c64585834a000229cc31f06f5124e18d83328877312c3208c54885b070c215c20d1a250f7e45b88c30d3e22fa1b0c78d0f821d6a1adc6490ac50ce60eb823a85d709645bb80da85cf00840264275841a0b6c13a42d583b6344214dc13d1ab902ce1af835d0c9202ca14bc4930849099e106827483bf182c1ef417f85da07b20bec0cf006d00d60bf838b02fa0e2401a839118ce04dc1c987a918d905f601a817f07220e2c0be81df026e04c45c08dd701f6336a0efc38902fe0e2c01a80791bae0e4c0be806f00222a343418ce101f62e120bec03502fe0e4c1c8838b02fa04dc6fe8ce882fb00d403c817f07260e2c1c4807303b60e2403c8073038e375c1af835d19e233840e286490ac61ecc3db87dd0f821c7c3c6842508ea2a240be41a18762174a06bc1b30193035c026403d896a144201ac17f006a00f2059ce0d0ac500f61c9838b18da37ec1c5839303b631b201dc7c90b7500d60bf839307220e2c1af803b006a336c6748ce717ae192407e81c505da068201ac17f006a0e2c1c9835a806b00ec0bf803d00690226084808d015100f601e838b027a022407b80fd16fd022601e813d024607141c5835f0166077c2b187b10f661edc3ed87dd0f821bd4383871f0e8a0bb414e829907260e2c1c481ed03e205440e386850192280c0448ab2819308fc162818f040a032438d41df85da07140f0838906c20d7431c86430c92338c5bf872b01c21bd43ed871d0e0a099c66e85a903be11d40aa4267871207b40f881c7034a1a1458940b385da07141c9838b06c20d7c1ae8ce1170a19242b187b10f661edc3ed87dd0f821bd438387450f1a037c14e8427010e08441dd80a7018e054201ec38b007a03d407b80fd1bbe2dfa01ec2ed038a0e4c1c5835f016600f40d0c5630f6e1f0454b403d87160e4c05983891be60bb40e2835f0c72190c3248ce31626068423a80cf007a05640cf87070fba1ecc2b084b5030906860e2838b03c20e240ef85a90dda3372059c2ed038a0d7c6708649137100d60e2803b02fe0e4c1c5836106be0d745ea8bdd0c92158c3d887b30f6e1f6c3ee87c10dea1bac3a2878d006a048c09e8b3701f6378a01ac17f07160e4c5ee803b17aa02cc01a8a90816703d407d8ddf166d00d60bf838b07262f741778bdf0d0e00ec5ea838906ba109c21283bb08ea11bc1bc841307162cdc17382eb071237cc562801d07262f745128a2907220d841ae8267053602cc07182110342021c0028035014d099e13181db037d07363ce87028077073416a84a903c20b54185817f039a11d41c5842d05da099c01d80f501ee25645c1403b87160e1401d8dff163100ee00e80cf02b21c2c3e086ef007600dc0d2801919da327c18d83c909b20cd2133c1c502fe073416a81e1061610b4176847507160d7c13380f7052e048c09e8b871a9a190c03b856315661ecc06787dd0e0e055a14bc0f701ea0714176840702fe0e4c1c5838906be32cc19c843b0c86158c3d987b70fba1f0438f87ef0e8a) (q (ReplayFast.packedGroup 6 0xcac2714e53859a19fa728c50509d9393e18d837d06f51b7636f86dd0bd21fba35ac6250d6a19ba726c2d104cd392e2ef841f0c9d3926016839b00e1265e30f867e8d671acc1708591132d391e315826705b2358a722c69d05860bea721c5bf0b82117c1ee82350d2139062c586929c7f0b0417d458f8b1e1a3a13ac0e704e938f62a285709c77101c1ce837a9c730e3c1d3450d89ce14323c6c01d0ed338dc09d450d8a1a1b8c3b447398f1a1ce271bce010f8938d639b87b10ac538ce38b872c9c630de42b74107820e103421e4e2f8f261c4a54ec3cd153938b60848d5c9c57369c37b4e299c060e921b2c3651a5a10822a3c5750ade189c2a34e27873e04dc0374e2589b22a3a711c7370ee9385e24883a49c271dd41d14e038de61dfa5d5cbab067d38063b2877898cb15844d987c498af1df41d34c4988061db25d5c5071a4d0d1618e84b1002e0d141a1839707692dd624d843e96b70c7470945b986262dd2139c2730ba5025e04b80f519662eac2dc838518ca0dac07c8b5b1aba0db402d806903792ba600c8a9e8b7316e404b429b8e1e28a426c8356812f315c574809700ee01741b38df3024635346328b8118920a6c1b4802119662eac24a8787002e346c043808d01be2d6a633c1b30356005c045823a98af315c6248cb31756319c1c2829b17f63192633c09700c50a6e1c28c6506d6025c201840116b60a6c6334cd180f6016a635c3491bd9315e04b846c8f2b0d5c3cc409799662eac08e810918ca2d6c04b8c670f2a388c62447958f2a025c1c08c5715d201dc6684c5782122d6c6598bab012e319c094811d18ca11ec20180cf02a61c1c38486831b4e037c0028e0294b718e42b94a598c56099a3cac09718ce315c1c8810916b632cc5d58129023a319423d840307aa1e5204bca5b14b2025c70b839f1be604fc34280770042017c1b48c6b1bd7035c11d4ceb83660132635c021032a02441734097823a31940848b5b080632cc5d58ae9012e2fec6244c69802e02540c44bfb80320ef424a8361064d0ece03d83b28b1304fc03743b3839e017c0ecc36d0379025e574809718d6076408e8c6519662eac24680cf070204245ad84031a92137c1a48a8f18d20eec70084230b1200020ecc09718d60e7c52c8a5b07020c6c2a5876f1af20ecc675840f09920d5c2e9856f0a3a12ca04bcae907020c6c1cf8a5914b6350c03d8bfb03b200b43b7809698db12c42e940978636005c047809715111dbe2088dea83b3155c1c0811d18ca04245ad840300ae32cc5d58c57006a0c540ec876f0a7e150463681db03791dbe24683650e6e34b43d884230776354c54741d998ae0c542ab803519662eac067838106360e7c08e8c6502122d6c201805703b231b42a083650ede09946d3870303d20002264c411081e13223b5c4710ed5388e1de8e0d000a2e1a397c0190e5d388608480629c3f384424a4e1d821211b270ccdf305be1a1270bc39f028237ca709c3991c41383e1bb81c09c1b383419347cd8736009c1a187cd068138361b08d0c9c17090c3084e03801600da700c1a51bce2fea16ec63105ba1a3a668c02106960e6c6684df9873e04f46f944db8702379a264c4c909b6174a6f5c55506f537a61f2833c9bcf01ec02f4de5810a017a24ac3bd0929378e1a5870e9bbf03041f04781864e1e041fd4b87880636ec23d8d1b170d1e5e1ca87368f2b115c3ca87970d061d9406f800b06790ce60ea83389bb70fa40a94dd9827e050411d4d0d88f63432086c10d1ba702340784dd1863a00b400b4cbd8dee00741c88cbc9b8f023c1ec83b89b8313645144dbf818e054a3a0c7410b7536ee094840501bd2a2654a8a8e82770e4c5444139827604e26dbc5410ac11f7e1cc87de9b6701e43d74db1804201f402742558bde09526bdc3d51af5368e05185fb0149363609b839f1bd5362e03e83a103ba36d46f54d8580fa00846bfc3a11b7d35ee1c984e70675151e2a385d284e70234139421f843e0f3a6bcc31b06fe0dea397c72f064d09ce20b827301e135261bf8d489acf13cc259425584aa185a6b2c08f07713586205840d04cd357e0cf81848ccf076c6b146578cce14e632b86af0a72174a6aac4df1451352e1d08df287670c6c249833106f6132426d83b30822174a6a4c4df0925351e26f8a8e9a771b8436f86250d2934e616e86310d29130e26784c29a6b12c427d4d3380de00a411d4d2187620f7268ac6f906c9344e2a285a30add344604380e29a1f100c0714d0d8802108a66ac40119a919ce39586729a170b641334d0988ae1d643b34d0781d20702675c37f09b615cc2f98a8e99d302840c44ce58be619ca671c7610dd107662a881c1037a0dec0ec841104cd1ed62b087b51aa20ca2670c1b70099336631a827499af067c0f54cd588ee108a668c331009e35841a04ccd870a018a65ec3d50dd21d8419e4cb380f2044c02d4b878f0e108a5c0c38100b92dee01d87a696b3040c6ae4b11873600b40e38074953f0ef41934a9d878a174a54cc7410fd92a5e2b1836308492a5626684e10ba5003e68d8403001e037a548c3bb08452a2e68d840301c6003e00787369513139c19f4a2986fa2a52512c3490e1d280e1cd802d1b7d27861cd802d00e926e61e4837d1abe0cd454787e78812102c26685d28fc30f5419e47df89ea0d0a3eec02d0ea5) (ReplayFast.packedGroup 6 0x350c3c88c89012e0e0424880f908460eec03d8a8f180e37f426c8c8b190e39cc0d28007001a00e26f7c3811bdd39666eb8bb49aab0e9c04b4d478bda184a2ccc59b0b320b8c2a78cd988c61a4262bc19f1b722a66050818a92ff00743f04791929a355463c809709120eec74e87910de636e404e80a102262ed425580cf000225fc196c19f065a062a540cb7d190125361bf8d4681db03b466c4797890a0e9233fc3b107b5188e20087968b3f12d451442c98592188c1348a990cfd16662cf83730b311ca64a6872918ad1c1623c8e730f0e1c123f0c3910fc129f62eb850b049618424abc5e10425254e2998d44929b176c10946c78d8e096c6924943886e12aa494c5e90c25249e6c88212901f18846cf471785c21a4a340c69d0bb3187c34045839a8a061a274c31d063e08d2260c80f002d0c3e3588d24802304c40828a8d00ba00441b3806e85e717b418740e784ba08ea00fc01f01ce0bcc58044bf80fa362c06c81b305cd0bce0ed8e56842f085c0d9818285d311d4237401f81ce2c042c18c9f196e0ecc2d885b301ce2c040108c9500ee386c76380e71602008403b8e1b018e140c1c783b318262a0453e81b71d96149c298851d1cb2125c1d687750ef21d843c1895709d613a400f83fd12a2254c1eb86d5097e250c3cf82e905e61cc200fc6970bb20f9c19e801f09821b5438b824b1d751c5e30887cf0fae1cc438b82e90352249a260c929129a092c26081a892af255c1f3833a9d7709244934e5981ce2c0401080771c36031c24b83ad0ef21dfc3c1899b07f60f546578df9073e2dbc037812302a603d407c805d070a32a270dc04f0a6a0132688c1ad09ee0672335c66b0ba52a0e11d833904da06ea4c8c10b1cb1261e0638e1a930b085c0da81828f1f042402e40e781ce046c628878f023a32a23c7c78f17820ecc60982ed01ce03d44c2877f13361c0a3c7c11301cf039c5e0807900b5039e66680e689e30ddc2d040e78766304c0738475195226143bb877f1c221a0c4cd89871d7e31443c7821b01f23ab40a9808709e1261e031836b0766304c23a8123130e07946288d5d04362dbc2018425084618e41dd82b90152098c68841e585da1c0a073c1e501ce37bc654498985da0562073c3b31826039c03c8bc1130a1dfc4cd81e500c603d45e0870305da3b524c2c7b9193d079607380791782327c1b3836b06da0e1402c8ca9092207944c3898517820ecc6098d5d16de04a4657846f037a164435985b30d7e26441768ec4930f03e46ae8b6e83cb039c03c8bc1193e0e14654849100b20ecc609812300d23b6c3bb877f1c22266c75f8c510f1e03e44c3898903ca05523c7cb6f1d76100410d808d0112028c1dd80c70842055c37cc63905ca0aea073c3b300be0d9c1b68385193e32a40de805b03aa075c0e081db01ea098c2d88a830246039c5b7840301c21be43bd878e950729fc541806f005208ec0da81850a4e3b2276dc3ad193d338e00e8ce29db30e6c01687db0682048c1e8845699c7338c3e24ed7819e2f0276ac11b18a1160e03b85828f9b15442d045839c920ecc2c1834d03b616c22c1ca7f0f9915f6016877d0b061d0c1b1857c9da7009c0284ed187a20d1a767c0c702b13b3613181c08d171a2c2124ecb80420142764c489128d3b1e06a8bc09d8b314410d82ba8fab02343ea4ec38f8e257c0c34e0387260cfa693c4b109f1338e7018038827700746938ce302753b0608b805a9d7f03f470a4ebd8436060a3efc02d0fbd3aee5b78caf02162df275cc1ab03053ade26e84cb0ba51e2603780710246071c3c44eb5873e01ba2c1c39b0efa1dd43a1877108b2115409183d100ea0d1c0e384e50b053ace0b7815b0fb50eae23c83aa8f1f0e9c3c783ac9d630e3c1c68cb09c630dac71844ef832212b42774bab80321ddc3ba87790eae1d846d38bab065139de1c783a89c17382c73b4d1389a60e1c6894eaf85da07c2684c01d07aa342419e4ead880603e406f4eab81fa11ec382c4010e093aa600c83268a8712b425c854316f613b219fc01d067d3a9e269856c9d4b03e45fd4ea3892e033c74a4ea180f204dc3ed4d8f869213642494197830a06240cb8d8e9d3f056474ec0f51b7138be1a4849288d70e04198415d82ba11aa260ce2f09813a6e0fb81bc8e8b0c743a24e99895a1bd274bc02d07360d0211ac0bb03bd089611a822501b53a560008da70ef20eb2749ce29006d3a4662b872904293a3e1c58e8d892e0e92745c5f50be2061a744c37d151d3a1e23182e30d253a161c2812100c53a0e2fe824d015e1cd2025c04b0a6a0d5a740cc47038a302273fc019006d39f610687229cf7082c0c34e798416083c0544e7789720ca271ec5a51c79193e30f89970c9e1e6c3f44e7588fa0eae1c683aa9c1736b41d34c578bb6382a0f6c1ed006a36f462b40c3818602fc00b4e738a820e3c39b4e718eee385a22dc12307a2116a711ce230751387e70f87769cdf10041c6876c9cdb100c735c0f9092939a624483a49ccf0d2c3e64e658c92109a731c54b038139861cf8df286c30c9c1b084229cbf0e1c02e426f86da09bc0e04e5d803a0cf272dc489077a0e946d683269cb3023413780f09caf0e843424e558322141c0d446298306061429287c68aeb16fc30b456d8ada0db42ba44fb833613ea2b4c6270c520dea195c5690a4e)))) (q (q (ReplayFast.packedGroup 6 0x9440d681090272018c1b58e2c9e1b3c345754f0f9c560ca2786c1c51abe3aba780c53f03793b2631c8ec89df707143248a9781fa2a5a6e9c3131bfa2cb41c78e390eee3c04001844316423bec1b18443164238e43bb87571c22374c57880fd0929374e6838dd3096a0c92780ce390efa36f43bb8757071e0c4c19484b51a0e2bc41768185033e07bc0e381bd088614fc1b68b2100c63bec084805715713bee3b68e6f07fe100c5928ab91cb304f47164dd39d0a0ef459045e38212374a2a1c38b00321ddc3ba87790eae1d846d38ea906520cfc72e80390bc606441d785428faf29f43d587d6924339741f489209c5712d468347cd80ae39623d3c359129100ee01d87a70f750d9e00c82758f8a38ac3bc40bd817a171403b805b00be0d9c1b68df30382046c13a40c98742181c30481db0f9902f603b802100be32641b383691c3237cc3428017017a3bec78080c89e172784784c1c702fd3ab60028d1b1d593c1e2018e729e0b0fbc4754f03809e33841a8470588021c12780c19503663bea77fc25303053bf614587289df7372c11d47cb81f21f2a77cc20f0416029a77bc491185d372e6e5805e9deb0d444a44ef38af21162778c11b00b53bbe3418eac81a7034c04580a49bd703d4211495d836606ac11d40d780d237ac06b895c9ddb0f5422b417f838a05fa775c01701160ce2062c0d301160312774c8d1002d3b9e038836f06e60e7c00b81c300da03ae05e80ea9dcb04a470a4ee38cf61c82770c5530f7d25764ae81429dbf0ef45f14edd890a2f826f5c021027e01a46f540d7804201a406b81389db712944ee4e078366381a588c1231621385607b8e149d3b0e6c74e435b838a0d6a76ac3b5002d3b1e2018ec68b2705642c984289c6b150471a4ecb84de025a764c21b02360ae236dc3850db53b1e07c8422890f02ac05183bb010e2e1a20bc4171c59055617a848702a93b1603481bd0376155413a4e4780ae100c70b87bd9ce61dd238fce17001e1dd2174c5410eee1ef473b85810cf60ba20a0c141067206d470344578252101422b45198a3207c2181ceab0c920c0a137c10f04de018a28ccda50e3d042e046810b0145099e02b8e46828327840de81bb027a05041b6855500c6046c13342db805a0c7416d8016832f37f40cb84b10a32138c2fc818285b727840dd80eb85b603ac0a14af5870a2bd2086c40d02191bde5ea8cbb0dee2c4a2c4c0211b9100a601485889d770c741aa88089d3b18243058e95805a0d1a73fc38f07162c3a173c0d505cd39b61c7838b17a139ae1a880509cc300745d54a6994d21e5a72cc38d1c8f101439b40e1880a04a40704e03841e08340784dad824619ec22c4d5589ce380a685c1c11a1606f2631c18918c615ca699c3271a1f36b41d64d098eee0eaa683c21b031132066408346991336d46994c818c16030411d47738ee61dd2399c3950e65257606982e68b8f19f44ae43458b8e0d1263cc3791a0d2a2e02b8a8a801f015c0074c6f87223422633c38b1c2d2e1e07c8b868e53090c394473981021ce2008c07900211a06161868089df141c2774c63854e391a3ddc5070f7531561c08a8e8967154c2594bb5817636521dac60b076926562f5899496cb29a41d34af5881a1d12534cdad0651299e6d68e3880ab06dc02a49878802115a3dfc5f909c5082610482071a1d146625885190f7d255626f818492a31b144d14921803a39fa136c38b067d06fe2a5826d037d1e4626981848ea7098430b417b89ce2552072cc6f0f221d4c0bd8b6501ca2bd4490835d071a0e2c6408c631b1a0d2c5da8c55092e0eb43bb8e111a9a39ac63c49218f2224846a68c789243261c3bb8a67028a1dfc4cd8e110f221d4c0bd8b6501ca2bd420c80f90806124421183bb14d231541c0834f06962a3c255895f12a20f9c1fa894b02a6248405d81231cc20f82534c17b1cda2d92533c79101ca2bd45348a67176a03546d9836706d200841738e1918cd261e1d28e8d1cb2122463c479181ca01dc57a475381ca2bd403b80e515ea1d4c3928c79012e12244a38d8d09451d4e5da8097092e251c6a684aa8e370e5c1bd417b81ca2bd403b8df9002232045da817b0d0a042402e8385070e025c25384850766076c19ec5b3129d05ee0728af500ee0d9c02f40e58f222ed40728c89026f0e1c6d940e58f22039472c8c7881cb1d4c62a83bd0f222ed403c80e50ea6315404b80191d521d7c6a886f30ef20cf41d58c81026e389c4c3817a867b1e440898bb481cb039423a875318aa025c3c88bb5003201e46aa87db18c60e2c1d287770eea1de43ab87611b4e3aa438d833c9aab1e445da80790263056c02d40e588ea1d4c62a80970f222ed4189801b0012002c00e8c6300f20e6c0378ea1024604c46408b65071a10141d287770eea1a0c3b88e7301ca0b26164845899f3024c00b4797871a1e5a645c3d107f92dce200842495030c7c5b9479198de1e442218c788f2312443c880f501f22d94645838d1501322e3a98c55190f006472d47918ea631541de87908e5f0424046872e94b7109429f8a5a8f233aa43ad8d511a5a1de467c47538ea61e4470e8b64980f04245be47539a86025c1c5838f18c6322c03c807b005a2ed46038753019e321c24b81a51d291e461c087911b662ed23c8cdef18f2100c6aa87791b4e1dd43bb8e1100ae) (q (ReplayFast.packedGroup 6 0xc4c02b80f90116025c75587871a3603841318dfd038230ac29f8622811704a423d801902363c3c10d84870ebe031c37986e8806f006c5cd83250886309460386db1691006e192808b00362f5c5ed80190626110c5ea8401006e025c0e286491bfa2f742a083950b721ed471a8bd9096a220443d82998a6a061201bc01906263c3c14c8755001237f45ee85410c45006e0458325064e00641b280970b26110c00d86eb0de21bbc7088dbd04ca3aac0678cbd09022b2465d401b8b260d9404b82ed003200dc0678cbd02fa054465d801b0faa2dfa01bc2ed019e00da2c9c365012e0bb4067844319b60ef424680fd0c92164a1b2c0cf00323c3c3af86f306c900de07b8036864f339c19380970886337c200865f81fa2fea193ce8519be10045fd80f9064d054623d8eab01fa197a01bc129006e054400587070d0636ea374c0f9006e054c0058eef0e0d0c9e1378b828117022c192872f180e2cdc191844317aa2ba41de84030eb61d7c69686f3064e025c33c8e64864f046c10d80ab1d7a067c00080c70146023c0c485f7079d0a6600c8f0f0e920cfc01c408b8e5e0c940458c07019e110c5bf8ae9091a1d743ad875f08e234b43798001033e3af477d809681170c9439784430532022c3ae875b0ebe36f413286f3019e00040cf8ebd012e0bb407b815102463c2a045c019065212d46988ae90116337214cc019064e1d743aa875f0e8e1bcc14c86f6864f00641938f0f012e00d417680f715d21bdc65d86e90dde033c00e876104ca37a40ac42999a36100c07c805700320c4c4908097006a071417686490e6e0a6429f8ecc9243046c75e8063033e0db401c81c10016098c071478b8a820e4c39b472f864a1cbc6038b828e5f2f6c2218cdf0db703e42018bfa8c7f25ec0de40ab8436046c05580c706cb0cfc000432586262c645628dfd163615041928b15072a12042218b1308020ef436d8003000a0d945c386490c7d1b6e70680f901fa18fe7658ab289731b5418543259bfa2c6c2a08ac5062618fc0018c071566110c58983bd01f2100c24a87870f161cdc6a88393064a2c1c25a84b901162c5a31fcac508862c4c1de83270eb634b436d84030c7d1c761ea88c68db7125407c863f980e2aca2a1c3db118d12ee07b8dba88b307143248e34867f067c75e42db85ae1a4a017c0bd005e0b6c6fe833f071e11645d1838d18760d742218c35180e3a945a9433f805e0b6c6fe845906260cfc25d8b9f174615042a18b9d08f20e8c3bb87750ef21d5c73782671b4e00243978b2e8a870e9c189877504ce1b6c59744bb805e0b6c6fe84ba867f110c2a18ba3173a0e9c189877513f20cfa2a1c4590032382c1d387770eae0ca425a836715d2306c0458c30897711644fd8e8c88b30c4c55e8ae1071e150422c8adb0f2e1ddc3ba875704ce2aac36d8ad9153e188a22cc45908862b6222cc38f062612441d1877513f2301c55540cd8f760644066871c8787033c3c0433f980e2cba16dc02f15be2e8400c8dfd18860e3c0678497074a1ddc3bc87571b4e0ca469e8000832f04a4202845882830d041a384f506b103261de84891a6502fe1c587770eea1de43ab87611b4e2484754402f9c5a282c064802f1c720eb405f8dfd09122f9a05fc3ad08ea0e9c1c6835f1c720e147428dfd17d62ecc20381c5017e3aa43ae84710786158a05fc385077610f2017c0c9141638b419f8777005e00643ab8329096a3aa46988edf011700b418e8dc91d3a061400b81b501160ce40a082da805f03245058e2d067e3a141c280190eee1d5c19484b5005a0c746e48e9d07360c8c0cb818500c6017c00b81b51d8a278419c80bf005e148c1a04197873600b40cb84b786b20d0a19fc33f0f8a38e46fe8bd0867f00643bb8da50eae0ca425a84431bfa0cfc2a084b71792341c1ad8ba8896f006425b433f9cda00643bb8757065212d4683833e896f0ca425a8a08867f00643bb8757065212dc25d8ea90eea1d846d28a3514662f445d9854319c6397419f81c50ac60ebc3dd863f16f538b650580c908862f946d6cdad1ba712241d64dad8eee1d5c574443d823a10f26a9c0391a7b12d46af4d2f8236018a5bec08b15052dd61d081db0f4636b403a4b11876a02a405282531a792b261768abb82fe2c440ab4a67838a3aba505cddd13f60322504cd5f19c5150e00e8542940303e46dd49fb80321ddc3ab8329096a04e63bc8da7019e357c00040c9862604e474e8a0913de28041c583a70eee38446d28443140a124477d89fb0192282c723826f13d904e609c8acb08862b1c6fe8acd14ce38e42a083130eee1dd44fc8aa902122df45648e6f153f000c54f49f980ae3c1a3e5c40716e91be627a83468273374c6fe8ddd088604e41c78e7f16460c740168017011a1f2c55d413988861df46de877713f2000c37c81390a823c047848af282733694189876d07fe354c7378403027207145768e59155904e618985630ac234bc32484b50271354e5758f0d038a354a715c1c50c92335e2a085628df31ddc3be84431b7a384466b86f906c615042ad8b23092209bc21280f915751be66d2811b00c60db410d8d071d7a06f425a819f038e157c37c81ee99af38ac78081c719ae3af2715cda51c5615824fcc7770efa110c6de8757065212d47878e5b1e1904e65798aef13f2391c0c28aad0312) (ReplayFast.packedGroup 6 0x6240c184d903710d761de8ec6865b0d741b0403f807e0a0601080771b95083e0f0801a807f00fc0f0822f0446082c1078189030606e4294852f1dd2083414082b780be0db40e04281841a0a02159c1a519c50a0603381ba84ff083473140d3870a3792044c1af13f501761d280419c0225fa01fc3b3007e0c746e4802d007f290c01f827f00ba27cc25285d104620f8c5218a4b143208b4106810d142a050c09483d51352249442b804080bb00fc525827f08ea2864106805d1492043450a8129080a31ba02ec033007e292c1598a1904160eac3bb8e110d06270c51b80fd0eaa343414183bb01c2022450a403f856609fc23a8a1901a6292401f804314860e2c70b87770efe38444cd89c3180e28dc50a80fd0806108c21283bb05163b3c77c4043805a0c746e4403f807e00845598a3d00360e1c03b805c807f034c524822d04460a0434b82b7007e046c182403f9df20acc106803f1566372451e83bd114a22cc13c811b146d00fe159820d007e010c4a28941127e179c11e82791aee1e7215bc0d30b86174448f83ce8503034c255827e81a709fc116822309360c345298281056609fc50c820d021a28540698a3705e203dc196811d13320a0c4c540d3845e08b411185c9041a082c08f82b701a50cb6117822d0446172410584370862034a140c22304fe126c529822d061a0acc50c823113e6036c0678281138628da140c20d04160bc4543897912fa0a0421b8960856709fc50c85cf0b8608b4111823104160acc1868a53065a27cc30b84a901b612ac0678975080e0e14410896b0d420e7c1bd897712e6161c347432d80ee0acc529822d04460c3413f820b125e082c40185cf0b8608b41118617095212ac49c84070d4e1a8449d893d126e10d42c742b384fe0cb4159861913e6292c50c822d0462082c49884a5019e248c50a81430252259a30cc2b313e60cb450c88991262292c2e182230ba208c410583dd019e25c44b783d507ce290c4ba802d0736186429083469263088c11880da9133082c0448898856701dc1594923886626c244cca4b143208b4118820b142a050c09489a6865b0acc13f849b11320cb448fc02115650cb618d827f08ea286411182310416083c4f980db019e005c4b6802d14860e2c1d287791b4e00041968ef89133292450c85c304461744118820b147a0f3c1de89c7113201044f980db019e25ba020c0411b910ace13f85c30ba2082c1598a49123e248c51e83cf077a24ca491c9231565247e50c82230462082c4f980db019e247a491c5c304461744118820b004e077c49a893100860d3c48f861907de24e2159c20d093604345258a19045a08c41058a15028604a4491427f84fe28642e785c3045a088c1598305146e35345248491135e355c33b42b39de209fe13f82b3136a270e11182310416083c08d80db014526d62e185d10416083c08d8e79014600fc55983ce8567286424b827f045a088c0908385136226d4203843f0cca0c3415949b5942a286411682230462082c1078a4b028604a442c80a3002e00fc06d49b1881a380a13fca19092e09fa4d7c20d041626bc4d889cd04f227224d8c20d041609f414589c2935f083410589c513960a0c4e9427f946e08b41118305041a082c4d789c5139609fc4da49af841a082c4d789c3051226c24d7c20b04f209ec4d74c8b819e322a391c02d07360c743914c8b97b20002644c02d07360c741ac87239daa1c8a38fc0f90e3d2fae004800d1ce5080e07e82028fab00b43ea4bd989ca1424645834697a303046908440970f137c1994b7f82523bca5bdc4051a2a03825b9ce6f1a110c066db847106012d4e1ab8d48885318e42144325864a25fa58bc54b1af10a5e20180f9052d080e324842880ff06bc101802100fe073c7734b1582122e02564c77b1ce92ace18d8dc8953f2e04027809d08d526ce3bd83aa8ecb35ec192c765064919ae4d98db680530e7c014465b8cb619aa51ac5c51ae128ce3958d0a81a7034c054820f0475040e04681030145282e687832893f7082c0c1495b873e04f403747ef9a4a185c2f684408de7082c37946dd8542028a34acd3b0dba1fbc2df86948e73190c66b46f18de21d0c180c77d1c71080e04087390602073c10149218f8e061a259c4c709650a9e15381c0896713cc259487b880210823dec7bd1c710ace105820d05651f861b184208f6b190c4ad477387160e8a3afc255030d1d7630286070dbd0d361a68ed28e4700b41a042978c820a5a085c21b02150ade21882b68b1314bc1ac41ab88561c8a05ec07d004202f46c6831d1d3a16240d5475b87ca376a3aac47b16e51d2668380968dd71bac1ee4747804201f468e413b834a04ea397c321002d1bc61c786f08def15540de46f3849e08ea133c39504cd1bc62a0857e803732cc00d46eb87620292374c48913f21b6e1c78e128cbf39d470087e08c4726cc1d145b99862306c2738c348b27015c2018e348117071404545818c9203ec21244879c720d963b98580864f149c1aa43258ef239d206cc0d501b106ae18e839b1c921f6c6da801703360ed41a340d9804201f405e8f03009a0c741cd8e9d0fb606ac2c48135191102f606c8cea805f0b4c183401b817a00bc00d408b8c92159201bc00b02f9006e00d8c2917360c9401b8c2708863094200808b169209bc32f80968117))) (q (ReplayFast.packedGroup 6 0xe34602807b180e0eb45a1877701f2384421183890776153c24a8a888787110c5fe800d000e000c04b8079172a385c3ba87791b4e00040cf84cb07850036200840300f6301c5a14009873600b42218bfd012e01e45ca80cf0922104c70b89370efa1dd43bc8009001a1d0c6d387830002322c0cf8dfd180a132c1b18401080615fc03d8b43038e04f44f044cb9ce625540134413812e0e3c1e1cdfd18090e2651c8a3708261d145a1840f082203e45488a8882832b442218bfd0646006457483bd1aa21de404b83531cd212241c4838f180a01e40168141172a0f441e1443d889e0d8220ac019019e12341de878107a23a5a1d0c3c9087902fe04b87c515a202fc04b40e78a96398c2b7857109ba132c519862b1502174c20a837a8173184c4af85e90ad5014603b805e809f0e8401081dd009e014403880b901cd18b6316868c865b0ef41968e5a93330e84694498b886e0abc33a497d8c6a342a4bcc4611bbd258605b8463028509ce08d8db880bb30b41398c1700ba37bc61b405d84e6305c2368113174a124402e83ac8db71324718405d82122d540898ba50922100c07a805d04e6305c3bb8e1112f2108a02ecc4500ba110c61b405d92c22e9402e8c3d180e2d541398c1701f2100c24886db0eee3844212864901ca25b608d846c8db725843dc8ba484e725845d28443186e124402e8c3d180e2d5407c840304e6308c63387771c22109431c805706260e2c3b6853f00360e1c6ab80770ae62b8c25a8019141509ce02e8c3d180e2d542218c37080625845d280f904e62fec571405d985a0e342218c3700ba308c4b08ba504e62b8c734877f13361b6c5aa894581f2068a36dc6db1c3a305a36dcc2d00ba308c2218c3704e62b8c1c68c8684e725845d2839b00ee37cc4a280c5024603d40848c1704e62d521c8ce730db501761c8805d182d0e46616896d08fa1dcc03b80bf15c501761c88961174a12046a18077185a017457149459cbe25124b0c113026e01e44a2c01b1702305a44cc10500c519ae3358e76900700744b047898ede13123adc50b10051bd60c781e3034d18ce28a8d348afb051476e44af84b6226210ac5e7042912562078dc6818b247c733402380460312173c07d05cd1196060894488bb00fc51343d381022a820f6c55703d90efe1ca878886c30e542be4341803204ea139c48d077a100c24a83611d5a1e1a013c027012d05f61e284c4804f24e4628817d07a62bc41a5870f02fa24e462883d315e20d2c01383bf176229945308c7509221e6423583450bee11743bb8e11068203d407c8b61078a09ca1a0c34b0f3211ac2fb83bb004e0d141c08c75063629945308cd5084601ec1ff8403072e0dec5b083410762174c31985e288bb0efc3dc8bb087a70efc5d88497075a24e4628817d077e2ec406787791b4e00041e98c031272136c62843d3834a31ac64143bf927214bc628417d82fa110c63a417d927231441c0817d1b662ec20becc5f071612241d2877f13361de46d387750ee21d843bb86831c220c5449c8c5114c6297c22e8af1003a033c0be826d1cba25fc0008003000a0f5c1e9807b0322301c5b0840301f2038c06f84230eda109438182c70c420efc25782450de911767088381062a0c6c03b8021170203d44be8b6100ae100c211876d0a7e3bb403d8eb5073e048c1bd875b08ca11744a5497d80ee2c523c5c3150f1525e61dd894c92df0ea41dd8a5680f701ec03b896e92ef01dc6a1496b869e37b2268c40706e301dc6ab407b86e231f403d896b189a134463f838709be344c19944d192d63134576807b18b625bc03c8baf012e0e2c2218c711c2e1dd43b0826d06e231f42738c7b09a2315462b8ea292d7025c03d8c5b071625bc03c8baf088631c470b87791b4e1ddc3ab8aed003a00646a9832880f725bc03d8bff00f22ebc576809712d6110c04b8c7115da0dc463e84351b5a31324bac07b00350dc61b88dfd18fd0dc62ab896f15da01ec5ff801b189a0dc40cf81a518f625ce26c818486e3025c4b7838f15da0e9c3bc8da700f20dc24b7c96f00bd25c60e381bc92df25bc4b8866718fd25c61c08939189925be1c38c7d07020e146268c7100360c4c04b838f074e1dd466889f902122d72039c3a100e525b66ab801a92d731ec4b3c1a51d4525861c58e928ed715043b58db686e30dc45d740ed85ea0392039cd7f0aa2076c009837b00e603b46f0495b8716396a4a2c4611a41250612a80a2927f0a840e042e18b220b8434741f383e6095c017411980f2046249ecd2d136524ee25a8c5492730ecc00d4937892e38a40be471b879a3152209c413063a1c6a49ac02112b524ce207841106f20e7434385a51c7a15bc2cb865d18d924c618e831b06a22022497c4911c2e1ddc7088da51df524961c78e689247043c03148a58226020c5c048998da2149430a482184b617ac369861690071a9c77e41a9842638cc0d442158482085201dc601095a00ea2e8c5d10b860f3a05cc0b7017201ba3cec01d07162eac1d3407180e20b7c03746198bda185a2e7ce3704d9172610681ba8b1f00b41cd8342810309fc0404587822e397a1c1c545070638ea203c07f0035020604083b314a10206040820f14fd02060408406886b0dfc21a452f80f20e043d74407923e08bc111820b080d020601f80811a8510d62688e2e880f) (q (ReplayFast.packedGroup 6 0xfac413823511b122462f884e2907720e445082871181203e1148d988d6318942f486b10ce11f7e21c8ce483fb095c0fe8da08f131a6430f8e4a8f030ab4365824f03f200ba3bdc1730fe11d6631586768e8b17ac271472f973a12245cd410d91261a9c44840b7816e0b8c23181431aea043425340bb817602dc2394701815e0b0439846f58bc2084c71986f48df7249c39e44af8bd612ba371c80f02021bf439f412d81ba04b2120c24112ad179606e86e2835317940d446f782e6348a379c01501451b8e057812c8b3b149c1a8419b8b2e066c2ce46d38ede2a12348c72f09f9102e2058569088110264f289e70d4e27421bec95f1a8e3a22197c37d0812102c262832f078e0de46b386ae8cd30ddc32ec2d105a6070a32cc01916c9194e15281c08c27144420a45c986d234ba2afc6530cba2a02288c6590cd22a02287c3630abd0fe61c3854b0ae636e46b18e6303ae04242e443d7832615ec276412d858e367c09681cd839a1cfa0c7c18f03ce069a17dc4790802388a138c09b030507c65198570839304246dc41b58a960e1c1bd41ad8d761a3a07fc62104d503460f080d108da03fc26c812b99d2315207fcbed01fe009c5ed8dfd17e611b407a8d430702110c0848be5007a100c71c87770efa38446de807707ae2b2c0d2878d179e27840e3848903de0a3421240ff83c2006c4b68bc081a3006c5e040c98aaa09c40e0403d876600f455480c912ee1b4a064c03d06e22aa201ec03d166600642218b3901922cda01ec3b3165e00f40658b3f038a25b459840cb8a960dfc73184df18c500f659b80cb16660e0401e80511551032e01e84d1155100f601e838f1bfa2d0201ec0cb007a2cca065c0190192184a01eca11141a0ecc597812b167a06941d387791b4e000406880cb0efa36f40f581f1057e072439a86fb0eee384401e8b3b08fa110c59c81b519aa06b407f41b587662cbc0d287791b4e00041fa83e9036906b62008cd5051e108201ec12b167a0ecc59781a5074e1df437187750ec21de46d38001070200f459a8a11141a03440658dbd03d607c415f81c90e6a0e5c0d681b50c1e0bea0e4c1c707662cbc0e486f285f70e0415f81c70e9e0bec13b89e11c920f5e7628062836b0ecc59781a50ef21e0c3be86e30a2212d462a8a2907762ce424483f8835b2cd40958b3d07662cbc0d287791b4e1df437183d10a1e139474a403d80660cdc72e833307de00f2095c3b3165e284c5068a11141e1a4459a86f715521d145998b37071637b41d385cf064a1df43ba8779167636f43b08da71cba0f5c3ac819f0a6a06d40d6853703d607c40008dd903260afc06883ef0e6a26ac380812a8eb31d144b98b328e8b0ecc00d8691166a1bdc554801909a6282459b46f792d6134459946f39bf62d02348c691069b06dc03b834c8d230ecc34886f3076637b436946f386921b4e00d8b328d23344c5a08b37155210d45998e390eee1d5c75483bd0c27110c59c450f80020fbc28745d984b61b4c30c40e98c6a03a4726428b8bc20a2c10945cd8bda1d4a2e4c2a914b115e61dd893a86bf0f541b1835f08fa2b243ac84550af239d4700833a8aff10cc1e7422f88620f3a044c0890419073e10681cf0b9108361068a45007e01e415b41f58afe07d41058d8713f507d60fa822f044606e44fd457f93f606dc13f81f51cfa16c20fac20d03e912de016839b096d153e1cd802d0a9b3a5c28e834683eb27ec0fa81ba89cf139c46744f1880e247c5384117822e2e0226ec46705c6030434885cd07c5103e5cf840f1739132e31b8a8089730b4c0fb830c89630b4c0fc830c889b0b14134443b85ae1aec18644178036304a049c21b012510561b483770ae509ae163826a8827113416785d8882320ec00b40c586de13c2036c02100d9024e06280930375103e23d847917350f0e0bb84b8873b2eec2428c9a86730ce401380fd01f62cfa1c4c47d17c10ce60138be501ee2e22129c33904a62eec07b8b6a8673312c5ab80f9174d094e07e80fb16650316062809304a60b4c1828173056d031606281730136016a11cc2390876009a11cc6450c8632a2062c2530189066622084aa8283181c16b86f281b7244c2858870805700ac773409385a2024c1298305018b01fc06d409382be024c0b9825305a2031451a8a8d1c9903160af816904a6082c11c80c51c9a0ce437b40c59aba0dd41bc8cf9033206f205fc0770189002605f8bf7003600246ab40bf8012350a006c77b0f71002603b800917ee02fc5fc8ad1001a110c5fe8079082a2e52004c00d15a21e6404b800917f2050426f802682830c542218bfd0282301471c877513f211b40848b4282830e2c2218bfd1cd21e642358381063628e451b804100f60e740a0837b081e104454a41418bee28e451b83c50a99002604b800d08d60eec2218bfd0012050403d847908020e243ef8c04871339dc3bb846d1c2237aa0a0c009001a1e6423583c507020e5c18d8a39146e1e22004c097001a1e6423585f707022b4451c8a37180201e42c78e97172a12c41e883b10ba6050403d841116b6033c0048c05071e0f0a0a0c44317fa12441c683ab0eea1dc422b89871686048c20b400d95a205045fb8079172a025c067800d17f209d41c583c2801b110c5fe809700f22e540678491070228e451b83491802002400683c3071e) (ReplayFast.packedGroup 6 0x1a3c3498e870c3a18c4222845f10a2219443580b5037e09641f7881e837f0b5c6d08307028a05c413b812d106906e6029887106ee0da4292857280a7014c0dc825f055a0b940df42ad81ca26cc4e4887084bf06e402980b907660c6c6088a7914f603942888c4f05de06fe4388257117906e60df82ad082a06e4128c9950c5106e607280b907660c6c608805304be1054190831f138e094415d88bf112a21e434c86a50522230c45b8c4f056a35d46b6845f0bee06e230ac3e711650aee18d82f505de1a9c2578bbf189e0aec0b7881684bf0c6c43a88c104be094417a82ef12322efc62788190d5626ac15d44af8d4e1aa447d42ad80a6095c062c24f0305014e02980c5037f159c05c831b14f229ec288836f06d20c841bb86570312398c3158d7c818b039405c83b30636304453c8a7b0a22313c17780c5117906e6459819587ce22d2062c3b306ee00bc257830680a70ddc1b48571055a02e418d8a7914f60ecc0df8a0900a6285427e81951b1606e2029ca0900a6164427e405381720c6c0df8a09055a0ecc6088a7914f603940628195037212fc5df82f51186230440386990092014c45f41bf81720ecc18d8c1114f229ec0728875037e271c433861505de17ac3098c4e837f06fc0728a0909fa164443b869b10da05e43fe44fd86ee06f2257c2d1038506fe05c83b3063630440728bbf05ea219c185830d096206fa156c321063a267c43882ad063a12bc05c831b14f229ec07288dd1326184a156c321063a13f4119822709ca02e41d9831b182203946278307055912be27280b907660c6c6088a7914f603942888911189e0ab617789008173140c05c82ad095e21bc2b3878106420c74486899f03091e06156886f0ace07d405c850307660ddc1b4832106de23a428587810c0e189432b85111afa0622484c58b09f11e062b381f501ca2424350890112221e0406285b48f031e040c4491186420c7430484fd0a22089c6a7490986420c74488899f10ed2406190831d1176267c43348e98ace07d40728321063a240430484f909fa162c28882270466242418386a1117121be1bb831d0a060c8405c82ad095e21bc47484f90b1a06f2474c31b063a243428589010b3a233a437c4af055a02e428183b301ca237448689c5121e21bc34c86a504ae24444798da102f2204246ec321063a13e4190831d133e162c43988750d3221da257c50306420c7425784fd044e360a257c503055a12bc2b3882d9ae60612257c5030172039448784af12221a744ac88ba895f02e448782ad0a060ddc1b4882d117612bc2b9482d81ca0c7c18e86a911e626346a3882d11ba0fa4474898f88be0f6a156c50301720c8418e890b09fa089c4e5898e81730ab4281837706d202e44fd4a138a0e21c24fdc2ad131f263c48949c984be272a4c7c60f01c90ab628180e503ea27244fd8415031235cc2fa82ad131e284c28286a11212286630386251501263e45f850511710ab64e489fb0a0610540c484e507660ab44c785b4942727ec4e48503142627cc5078816851708f4145498f83e6263c0624a1586ee0dbc0fe8257096216824f9c9f31199284e4a989fb9392140c18d831d13f5272628183b3139216d2508c047014d282e28488d29393358c50581830c52159c1d980e50b222724127802f053e398a4e4c9c70a1224644e4891a9417282c4ca856701ca2844509881b10321a6440b4a138a0603945078a0c942316446b14a0f86360c740248354941b234c46a869911ad282e2818a09876616d2086c10d11150a26190831f141622b446082890d42227c504891c94170c8418f8291051a1a6444a88a1118628262fc8d6c938f271c43a49fb93f60d4446649fb86360c74283835110d127ce28288d293a726540c149cd9226242c284887093970ddc1b48d890c2a17ac2b549c5938a243a4e4c69d117d271e43386a710e5271648686a71175270e1aa89b59162234c35388d49367245448986a7117924c649888f8935705bc47e4931922a1a944894857922e1a844894673922e1a7448a45c991a616b61f588c68b4f20941fb88d280a7004c4c68d4500a514e600980150981139e1ba836f09d211ca193c3db10ad03964d580e501cf25d44d840e593620c742e48cc306420c6c072808501ce16b42d38cef06aa13e42738cf281cf17241398aa5154e0ddc1b4832106de15bc2b885f10a7219ca072c5c9154e0dbc1b4827301ca01744988bdf05da0c2c552832701cd26c61b4805e85530aa40e049af8ca6060a4d5c5c90636328a2e4c5c913560172142c28504f609f4443428590f20a1446049ab86d2379a2e4c931063607842e48bc5003624c42e489ab06e22b3a4d5c931063a17245e9838b06362f141d387791b4e00643ce801d00722fc44d4c19f0f2117264d481e11262172413980e506160bb44038327864e22c23ebc3ef11690c9e18d831d00ee0c9c1fc45c98b9207844d485b30aee16dc07281e1126209dc176830b1162360429a851d0a6222e443388bb117e1f5c3dd49a991a20c6c18e89ab102a01dc4d4835493570784498831b1356006c5e249ab8b92078449880e506160bb445e49a986ee0da4269856e926301e449849a799c634f45b2493192620c6c18e8353101124c6498801301aa33824afc31d06360d4249dc8c709d22092493c8db11c2247e18f831d07ee))))) (q (q (q (ReplayFast.packedGroup 6 0x144445d8509138e06bc2db45378636014c19085370d6a1d1429b895303091ad62928533030914de06288bc8473039412b88b10a6e061a0dcc173047206e2347cd4111a119be18f831d131d08e618d80e500a608e41bb89af06360394029823906ee19bc4ca8653031119be07286a70c7203141bb89b30cba0aea0dcc377037205cc226c053055219d20dcc1b905ef039448c86a1123a03144d9828586ee19720d7c31b063a06c40d789c2824b221c07289190d42247430382490bfa03144d981f50d1e23f4029832106360c7c43a8185030607a42fc84e3150235b428185130c3a22b44e28207057a0a140c881a70e221c5439d87310e9e367c22682f7021a04942c88e8710c119760de849d86ee0b8431881c0837306e424e46138bda0f3a24ec05306420c6c24e85eb0c26138a24ec25503e7061c6a088d48373014c1bb85e90e5619ba0b9c1b9106e05cc12a88488373005410880a302e621244c687530bd6211c299818682e705cc062883900a6039435386ab0d422134421884f0d6a17cc41e83f5103a12ac42181750ff105ce062883901ca004c1b7811502e6212435586a11086213c42386b31a2e01d20b9c0c51072045402980e506420c7c302817310861a8c423884f03ea196c3584173818a20e408a8951103a10c441e837506d20c7c18e87ef0452077c1f4883e822b03941ba8369002a213422086a7109217344a040c5837204540b8801506ea059c07781f3018a10ac70740c5837204540bb81f3018a014c18f831d02e619d424e843107b6237c417865787d223aa0b9c1b9022a07cc062805301ca0c6c0b9817106d20dd422085d90bcb244c48b86991229045608a81f3018a014c072831b0cea05ce11c8914822b06e408a80c5102a07cc0dc80c500a603941bb8375063600540b1817316b2028c6d1820b049e179447c88471152217406e8b6f142e2d5c5408643122a189412a89170d3e244a2f2c2d11d360c1a0f9c377127e07cc0dc801306de0054051817302be01ba0f9c377054d06e61bb81bd018a06e40fb881483730ddc0dc865d061906e6185824f04b21792062c1b9018a0ddc0e0829f1b0e060a062c3770b4613f40f980c5005d12e62318d74837306e425c862986ee168e0fc81bc8a230c8418e89088973014c2db81b9902a0ddc74d81b906d2365c03140db81b6240a151c0e506ee06f40e084b90b220a8c12d84c28373168c05cc36900c5014e1d980b909fa0b4c02986f703721444186824f0bcb1bcc2d1c2a11c1d14460b68db883730ecc05c84fd05a6014c37b8015005e365c12780a280a706e4029819f0636004c18e8e6b1d75130e261851111fe1a6447e45118d3e1a9448e44c39232246c34d88fa854f0a7c0e0428990b2210c45385e51055078e18d831d06a506e64d4805281730a2426181b900a6067c05c83b301ca0c6c43c81e3111622f40fa89a914f614444608629117e1a6415388c28513014c0cf87910372014c43c88bd033e02e407283770636313c3148185038222fc2b382630511133e190831d0b1a1f0a261c4c31abe014a261c31b0766290451e80b918220ddc18f84c30e560c6c1d980b91822133c072837706420c7c2d186570a4a19a4506465791a2168e18d83b3017230441bb83690a4e15c212bc8b104f614ac4d941b981720ecc072831b05ca06e412b8c11095e168a309c52b11a912be13d84ae8b4706e420a427b8a4e14944da42578766039418d82ef05ea09ec12b8ba70cae134c18d8a1d0c25095e13d805303d206e407282570ce61ff415d85310b451f063e0891d0d4623f23e0c6a90d3a23fa2d1c8d50d3a235a12bc27b03720b94072837706d2095c2b584af936614ac4684257837209ec02985a3095e095412b44af81ca0bd417781e705ca0c8418e810d0b2a0b8438b89c50c3a18c422281910d1e1f0425786a7055a117c40b88ab10be23b40b780b5025a21223e0c919103222b447e816f02ca05d442688610f8220ca347c6a90d56246213dc0e500a6079c0dc82e5076609ec347810d054e26ca3c0c4af12321aac47e468f931a1f1c6a3862b802a029a153c5910b6909ee072805303d206e400a87fd05761f1c6a3898d014d06e605c83b301ca0c6c0dc8a7b14f2304428882ef189d06e602983b301ca0c6c0dc868f041617d4153878115021894315881f03d22fdc13d88ab0d4222ba40fc8850ffb1a84444478194820bbc52a42a786ee0a9a347c05304af067c12b465794820bd4510425789a6061a029c25700a606e62f4860506ee0da4190831b063e0dbc00a8d2504aa268c1118657079e029a029c25709fa0ddc1b4868f00a61acc2b7405381ca014c0dc868f0f021ff4439853511a51ff635088770a6a235a3c0c37706d215ba347c1b904ae03942b3885700a6133c1bb8321063e19a66b681c0837306e40298867117a0ad629a88b0845f17cc11742578372014c07282b504ae14b64d9853513690aee48d869d12310ad60dc805301ca271c438853110d10ab607284af0d4e1a74743891a84bf039446088bf0d321a944618e87116d095e1bb83690a6614b42b541bf837e2fdc17a8ba6837f0bbc1788b968373014c0dc81bf06ee0da42b88529082906fe0dc825707660ddc3348307054607020dcc1b910e2159c0c241b980a60ecc072887510e2168c0dc88730d321a9443b886d05ae) (q (ReplayFast.packedGroup 6 0xec45e8257116100ee072803b0cf61a74083867304ae235201dc2e501ca00ec48e80f1136624640ad89070162140c2828511138902c601d891d01ca03c417289190492056c48389b513660c6c18e80b10b22063408687ad0e320d4429a818f138d02c601d891d01ca03c43c082e5123209240ad8907136a19bc47789b306360c7416e88ad07de0f9c1a983511066238c019851d0a6a027c4e289c70162227a0c6c9b30aee16442c5810d138a064c276415b81ca0b94078815b136905ce289851082b703c407282e513660c6c18e859c81e300ec07888d50a56257a078c03b01e2245208ac0150b9a18640ad8daa81e300ec078853111a903c601d87c703e502de2988d468163141c0c88279035100ee07286a901e202dc01d80b10f8205cc17085bf1b3606e2058c03b01e202dc08a818d0362095c26788d70cde0b842df861d0c621d4c6cd8869118a233441288c71146233c12281910bbe02c430183af040e0af474c41b1831a0394190831d0ce6237c481866f0b2a177c46888eb1216350430183af142612b412a889b040a0a2c393872d0dce1e8431d84bc831b03942f5875304a219cc46f882f0cde195a01dc0f1016e03940c681cd022a087401d867304ae235a01dc37706de0c7433784b91d0e06c430e823d0076264c128859a847b0dbc4af82570a42166201dc57711a221a446288cd118e228c2c585df075e081c01d88ce843b350446b81b10b7e366c46841cd81ca1aa410e41b9839a06e210ec17312a608740dcc1b904a223c210ec0e502e6073629888ca837312d4490411586360c7c2f6815b022a0f3a0c6c01306de01d20adc31b063e10cc309414986420c74467851f10d102de07286a705ca004c1b788491366041c05b8149115618c417080748293098c707412f825e162c2c889c503260432097c18d01ca0c8418e8501138a064c0868717088a04bc0e68268816f0394083878105ca26cc17182ad08c639042c889c5021a0b8c23180e50d4e12e445582ad0b22270418e84dd1c821ea4476815b016e0394353819304fa081c4188247016209ea078c0e50d4e0b9400a80f5051e0ad44d98781020e03bc0a480a31062368c05280f1029622ac15e821d10be0b8c2318e410371087618d831f01ba1b8c20c83ce829303d407282b50f02041c077828f0d4e0c740df885f02920afc160809f176a227410e88ed047a255c45580b50e4e35d437f8445025d0afe0a4828f01ea005405488e101e2107c45582bd0577037437142b581ea005415a85cd04aa02a215ac0f5002a25020dcc9c50372180407a80e50f02041c07782e513660a3c3538321063e10641e58d6d1156081c15e821d013e20c4123814b0dc6037442f82ad08ca1644476810d0162064c13dc7350e7a35aa10ec28f01ea005444e80a3047a255c393873b01fe217c0dfc2e302c225820dcc60101ca041c3c082e513661a9c18d831f079e34fc2fd8e4305c22274476810d040a08f44ab82bf03261c9c39880b510be06c61718cd8835f0fa44634187889a22f20b9c9150d5223e2092c50907bd03c6190831f085608746b640ef86ea005407884b901dd041e15d86a70d422472062c175100d02e62f9831b063e0f3a029c05301ea02e2029c0c501ca0ddc1b4832106360c7c0b981af03720ad40928053030e10dc21c85090c0e18940df88fb0a6e07d4359865b15023a2c0d88106837f03940628173035e06e415a812500a6061c21b85090c4a181c35588f903ea2a0474585351195061e4d9852d04f6061a029c2b50372031402980e506ee0c8418d81bf09c616fc2f889b305ee0aec216c2e103790bde029831b01ca0ad40df832109c617c40dc86a705ed06fe0928188820f06fc083842c824b014c2578125030a0c8418d87be824b12bc09285f9030912be029831b01ca0ad40628173035e06e42db89b3003e060417b86a7120a157444241258a06014c18d80e5056a03140b981af037216dc4d9801f06420c7c4e38245030a144c09289c50d4e18ec0c882bb110a35b40f488ab034e1c4439d8d18856b014c32082b50ebe0c8418d85eb0a4a138a15ac2b5037206bc0b9805301ca12bc21b86b1089912be32080c500a60394190831b0ca612bc0c3465381ca06e4339837706420c7c2f78668856b190407282b5018a014c190831b030a12be2f584af09c519064a9868e8c1f274c0c445b781ca10dc15885f50fa214222c1c8f90a6f1aac48945098a1223fc35088fa8a131aac351891a889b245c35188f8856b18140d78321063e196c1118d248553233412bc31b063a14c41a8423987ea208a0dcc0c5037222e4029831b04ae230411c801f0aba21e211cc0c5037203944d982a904aa08e2154c7c70b05095e0dc81af02e6031421b8439116e22cc45e80c504ae0fc441688be84af031412b83f1117d095e29888b0837306bc0b980c500a60394190831b0372095c21b85f10ce222dc271862511861a7c45e8525117d095e062805301ca0c8418d82a9136617ac12b84e28553031402980e504ae230418d801f0c860c8462784e30bd6183c45f41b982e603141bb81b90ca6230407283770306265445f89b30d32197446141b986ee0aa20d7c17303720ddc06281af089a23020d7c0e50c72031429b89b3035e0ad412b8184835f0394029831b0c7203144d9801f0c8222fc34c88c3194e) (ReplayFast.packedGroup 6 0x206a05dc285016302bc18d831d06a602c441780af008e2052058c0b1005e245c3378f04816b0fbc41740b1815a244a057c8d1015a027c04980e5015e07f450640af815a027c04980af016221a40b988d3119e092c505880904023684185849d10fa093c13b888d0dea225a058c0ad141a0392057c053101210544ba40ad813e024c017825b015a095c46b8da104022022056c09f04b6024c01783770c2e16fc48b82d7087607440d6409f8162039401d8093117e1a9445b84a90076039445f86a5116e027c44a8243040a00bc461845f08c622d442980af1142188414180ad07de208a057c0b5007622fc2fe80e5136600bc4618321063e18c46b682dd05c215dc2c5810d138a0b2c0c982210f5639441f388b90bee22ca056c03b005e230c07288bf0d4a22dc22f88b508c602b404e8614815b00ec42988bf013e225412185e1036220e204fc02f0076230c0728321063e095445f86a5116e02ec41c80c51ada037445a80ad08c6214c05781471046027c30a40ad80760c7c190802f118603146b688a1040e024c12a88bf0baa039435288b7017620ec303820b1502187407785fd1366014c07f885304be0b8c0df85770b22162c0a18823021a2714056824d058a064c34484a703961f8c20c81e10ca2155c00d40ff863e0c84017803b118603146b6809304aa22fc07286a5116e02ec41c837506d2048c05781471046027c22084a681bb0c7c190802f0076230c0628d6d04aa22fc07286a5116e02ec41c831d08be13743d98853015e051c41140c58076024c12a88bf01ca1a9445b80bb06ea0da42fd8198817700ec01788c3014222cc45f866f0329024e01d80930176031445b88bd01ba098445885311b05037645e882301ba0fcc45940dd816e22c2062c0bb0076024c08a802f118619bc45a80c511660fa441140bb812602ec1bb81c102be183a05dc02f0c52245c17e809304b61c2c2ba81ac8127039405d80dd01fe024c352802f025a14e207fc20102f224c206ec0bb01ca024c352803b002622dc06e825f02ca074a06ec03b0126039435288b701fe208c06e802f0076230c6ba845f0fad03fe07280930d4a00ec45b802f118602ec0a2837702c205ac05781d105b902ee07280930d4a00bc01d80bb118622dc07f8d7508be22d41f780c5104503fe07280930d4a00ec05d88b701fe059440340ff807602ec07280930d4a22dc06ec145015e05bc40340af8076214c4508621107220ec13580dd0e7a1cfc6c886fd0202107c45980af1046027c44a824312ad02be1638207005e00ec46180e5136602bc0978e828177039404986a5028a00bc009801502d203d409684c31262130416b81630dee21fc42c882b052a02ec45382070c420b1c07f82890e7a111474182db1c8216444798193111d04b607286a502d205140b3817902ee20543fd881b0fee04b405d8804825b02bc16b8815040e188414382c704d604b439e84451d060b6c72085911022064c400416982d205c40bc87f882d3004c00a884302da13020afc2d1049e0a7c1834093805e00ec1bb88bf12360b5c049824f02be0a9c183415f807622fc072818f038624c2049c89d007622fc049829302d1024e01d88bf113a070c049815f048220c20b4c84902da205a0afc0e5126223ec01d88bf005e246c0a2815f02d2217c424841d017622ac16382ba81770ddc05d409381ca00ec45f802f1236070c49883770e4e1cec049883102be05a442f884901fe22ac05dc6310859024e063803b117e005440b816d014500be01d80e50cf600bc26185e501261a6445f80bb0372070e0bc88168373039434c818f1c1e0b4400a830b061a0a8437641b18df609aa05dc02f007603940498699117e19ec2f284c306ee093c05d84b1031a070a0c7c201102d063612782d1053e0c2205dc24f01ca1a641bb814502ce05dc0b8885f1062212405780bb11560b4414f85a3060d02ee30f831f063a0a1c096844508a60f6c476409381ca00bc33d84c30076230448c818d031e238c04983f51065024e1ba836f02ee024c05d84a8831f00bc01d88c101ca19ec2f2818f040220620c7c67b01ca00bc2f281f5007623040c685fb034e130c127818f0619069e1bb8375046e0b44265418f82f220620c6c02f01ca19ec2f2818d031e14d4506418f81ca00bc33d818e831b00bc072867b031a063e4af8a0c831b21d40178919113e176c121803b1182039433d85e506360c74281818d120e283428e890f06a612b40198e550e221c4c3d2879307ae1eec25e88930aee155c0fc85b2831b00bc072867b0bca149c506415b8466089c100810782f20c32017c0e5016200bc083811511be09540c6889f0bce2564410850302b623520c6c0e5005e041c08a88df0bbe02c44ac88210a0623440adcd410a42039448a85ff0c3e226c48188711216081411f84ad02b613a447583af0dce1c9c3cf82130c8612f20adc3bb0c55041e48a869b11f100be058861b11aa094415480b10c36039434d802f01e3232c08a88c4805f039434d80b104b617fc18f831d11962564281851b0a66233c434819104aa225c102823f005e231c0ef84e912f202b44128855042a0b3c68f402f847e0644072869b1196177430f83af005e1b9438c83e90426069c412827703c20f0a017c4ad0bfe1eb42dd83d7040a081c4468897114607e414f802e8163))) (q (ReplayFast.packedGroup 6 0x238c12d82d71362041c37b883307e623f2052c0a5015e26c40bc818d037e13f41698015014e03746fa40a5815e26c40dc80a501ad02e61148b76814b011c00a80a7005e1b4430289b106ee0dd400a820b0bde2a0431b829f014a05b405c40dd802a0aaa05cc25b1362005477c80a70bde05940b580dd060a07ec0c240b786420c6c44840a38a5602ba023c9b10636005418e80af02b602e4051804701ca04940c38531016e0d543e38a10808f02e40ad80af1362078c023812f0cc20402097c0af02b602e409780a3032a26c40f180490bd205ac73d81cb0caa053a0b5c321063614ac271412f815e05ac0b780af017226c402386c3025d028e05182af136205b40c081e1061605dc0c781a902e2157a0c7c20f0303028c15789b102da073c0c6830b02ee157c00d41718446073c0f08304814702bc00a8171037e060430280a3031e195412a4181817202bc0df812f82b604ba0b8c0af13620c6c18e81b10172056c080416f86360c741aa85af0035053e023810081b7036c4d840b9802a02e405781bf02e2029206dc535141d02e605c80af037e02840a786cd0d8a07340a786c50d9202e42fa8437136205bc15883770332082c05789b106ee0da418d831d0abe15bc269818106aa036c5188a5d05da021452740b9838610dc05781bf002a02e405341cd916608e445f41cb8c0a17a4540414f829e26c20e1c0af002a06be0df80a282b702bc18d831d035e056c11882231b2a06fc18785d1086204320dfc9b103730c6c18e81b0835f02bc4d8831b063a06bc0d8c04706a506be00a86070c4a063c05341ad8cf2025a0d4c237045a157a0d3c22d01b906560ca86df01c9066e11f81a881830dd41b780c108d1041e4d881070075063e190831f033505ce4d886bf04020ddc0af81c0829f05bc4a140f183ea05ca057c8d103ea03c4057809d029e05ce35c81730075053e057814d829a232a04ec8b11196235c04e814d91a6169c465831d07e223145da85ac8163169c465409d8d46039436188d5013a0a3443e409d8d46039436188d501621fb43a887e90f36187c0098015083623140c78e45029a053c208809d1049063e122824710d2209429982f281631a0405884450896215409688c681e302bc4d880f1031a069c16b86b70dee23440fa818f1431069e07880af1196235c46886cb01ca1a7c36388d2831b26c40fb84fc81e3235401180f10d7e2342078c8d5004602bc46580c10b921b4446840af91a202bc4348149035e234c07886970daa1b2435e88b111aa235c30f818d0a5203be0ce80ef035a2232078c0af10d206bc46981f501ca008c46a80f111621a8446b8a190be6069a0d7c6cf12a5067601186970baa0c8418d831f0fd21e6c0ce88c50bee0f3c6ad84190aae192a0d6c9b1063e0c740d68680831b092401186970c1a26c418f831d119a27cc0c687cf0f4a36741eb8681111a06b622283db00d2231c229885481e31b24190831d0a3e26c40ff8179061612ac50a866d0b6502be4d880f111a606b40f080af035e235436480e5036222c40bc830b095619b400d41b18d42079c46b86b3111906be07888d3119a0c7c18e80230d2e1b5435e8a7d1162235c3e781e70f4a36744468681099e111446783db0e3a13ba057c0af11aa008c36a88b103d221f20d6c0f111a6092c0098015035a02bc46a80230daa1af445888d7035e10440d3831b063e17dc2bf41af8586187c01186970baa0c8418d828f05f21d3c3a687d30f3618443c4864d0a0623142ab8d5a815f07d41b486c90be2159c0728a1911ae1a8445880af00c506b607888d3119a06b40d7817111a906be1258013002a008c34b86d50d7a29f445888d70fb21d6c1618751112e0be4050828f082106b607888d3034f23140cec3e707ea24ea078c475063e0c7436780f1004623544a88d25104a08a40ef81ae8337082c2fa85d28203030405c810083331d640e041958b0622f20c9c1c501a1063e2f985e901ad06362eb85050c2105de1158237060905ce2f48a1882e30c6c18f822e82b717cc50c40db86420c7c4e680db0c12056c2f88d6e82b70c8418e815b09f105ae18d831d0b560d420b4c31b063e087a0b3cda9005d05961bb83690ae1058e0bb8d2282b70ddc009836f002a0c740cd86910b2d02d605a88ea828f234c1f788c681af249c06b83f507e623ea06bc82b01ae20c2080c147105204044134147828e04041f688da828f239c1f988d882871b4435f812f81820436097810d11ce0fdc476412f905620c41f5882881830dd418f836f063a0f6c0ef80c108dd04b618f831d01820f8a08ac5e10baa2272086c3ef07da23ea080c3e907ca20aa07fc9f3119d03be2bd8e52807700ec01188c0805f008c017891c81d3097477f40dd85ae069a06bc3f1123d03161c385728057075401540bb8daa056a058c69b082502be366898a806300c468840ad854203a2011c6390045027e17380d68127015c5bd404b86d624ca011c09f01ca02b4011893101260804025409381ca02b401189310986027c0498377061602bc15182dd038102be07280ad0046012e0098015102e1a9426040238162027c04980bb04b212c4057831d0096004c18d83510a3a06741a9804709520c7c11a81f5005e206c30382d708c6008c11d40bb8162027c049802f002a02ec062830b1c1e063436e40c58402) (q (ReplayFast.packedGroup 6 0x38ac01e826f174d02be1c58bbb0032269a03ac66700e9029662a83bb070e11b42b980f5085101d603a80a481532e8c1598bee814f042401e40a58096007404e80a5014e00645e18769177d029e4ad8bc3172e04ec5df40a597762f9c5f183411739027626983f880a719242b180b30c45012e1d9801300a62edc00c8a23007e02741c380a51332029c3bb83a7071a2f2c1c1804b179237dc5e940a787fe15146dc80f5070e38443ab8329096a15bc06285a50c7210bc5e98bc9091e1092052c09d00a62edc00c8e6d16ca028e25a83f8813b014c00d8bb680a70ecc5cc80750066014c5e681a50139014e1c084d91b822a3c5e483bb09120eb43bb8e1100a6018a04ecbcf070234bc1998ba9006a12d40e283a70eee1df46d28dbd0ac207ac29f897080eb137c1fc405381ea12242118109080600f2023c0131b5d00ee2fb81a0805f01e408b4023894a253a006c02f001a008a017c46d0c92046c004402388da03d46138491084a100c011400d9a5a0032011c1091699005600d8c0e80270c6c009831d06a601dc4d8401391a2008c02980a300261b4400a401391a20c8418e802f0a3e004c28180ff0076159c05b403b805e23440cf80130a060c8418e851f01fe234c05188d70292008c029869711aa187c0a686d501de22c2017c02f0026140c468802300a61a5c18e886911a6282c28588cf119a133c2888d27111a235c2bb85a5059a02dc46a861f033a265a017c8d10046014c36880f1002b1b3c04e401380760294017801300460c6c18f831d07b6005403a831f063a0f6c46388d10046014c18d85af0b521ab41d38775008e0f546044015802623440118053092e232c36486cf0d7a0052023c0230636234402985ab003e1fcc34b8311008e1b2436786bd0daa235446988d71162175422782c305da39cc327402f8076008c18d802e814b00ec009814500460c6c20c80a7193a11ec05240a78832051424880a5894a232a00ac6d50046014c34b80148147234401180a300a500ee468802300a600ec051c6b90d7a053201dc44511a2008c029869701821b2436786d5002b235c46a88d31162175401d4013802600540118053093e23444d88375063e0dbc18e80c10d7202c411a815c805f327418f831d07b600ba03ac71d192500be011831b063a1c746464015802623440118053136200541e8802f0d9e05d40a38824805f00bc00a404788fa232a017c3d111a2008c02988cb0b921b44078809c802b0c7418f85428027008c18d831d176e2efc0098015177a04b438e40158026008c18d88d100a62ee42d5801f0b522f0c188801508ea126c1d68bbb0eea27e409e803c802b004c01188d100a60c741ba831f06de04fc0ef846911961ae42e4401380460c6c46880530b56007c2d48bc30a820c745db8393177216bc5cb837500260dbc03a81c7005e369400a804708de19ec24340478636008c18e8bb70726287c50d88d100a61a5c1ba836f08ea1b3c35e86d509360eb423984e717761dd41e888b11c561d8419d885511a620941248e3f09d61c043a54015862223440118053063616a45e18bb90b56007c2a087f3063a2edc1c9802f0eda0dbc0098075038e00540238365075900be1b7801311a20c6c01180530b522f0c5dc85ab003e01d40e3831d176e0e4c1ba877705d20ea423a802e808f0c6c0118bbd063e0c742278451064d00be18d8023177a0dbc00988d100a616a45e18bb90b56007c2a08075038e0c745db8393062200bc3fa83ad10b21ddc3be876d0e861144390402f8636008c5de847d1771005618d8023177a0dd400a8447080a1124431803d1a7203ca011c04706d20ddc011802f0ad6039a01dc2490c221f94340402f815e036c0c28023805e008c29380ae804700bc05280a3008e008c01d80af0dc2244c0df866f016902960178047004600ec05186d8805f0c6c18e8351015d008e052802f004602bc05381bf0285029602380a7015e029400a80a9035e0ddc02380a5014e00bc01180bb0dae0b5c4d88e9b136205b41bb893f13620c743bd80b91b2a043205dc0a7014a011c4d8837706ea0da418d831f0bda096c0d383cf087e047c0b68e9b060900be02380bb1232245402380a50bda069c12d8605136207d410086d1150200bc18681670c6205b40b982b88177011c05388fd063e0c7406b88ef046a02ea06bc0a7008e0fac47e40bb87ee20ca054c37506d2028421f8168814f0294023831f063a176405781bf015205a4053891910660fbc477866f07b6126c01740a7814a1764057804706360c744d8835106a600cc02480a712260294057831f063a02a40b4802309360f6c023831b13620d441a980330092029c0df80b48153011c057831b063a26c41a8835300660124053889b008e02942ec80af06360c744d8835106a600cc02480a7015202ec48980230d2e0c6c18e83510a061ca205dc047014a1764057831b063a0d4405480230d2e04542818291110a090c74840a986360c744d8835106a600cc0248915014f140c4d8817904021b5405d851d0a4e203c1858023005e243c483814104ee21d40c8819b113d029602380a505ae029c0c680a90d82058c337802311de24641f788328153029c06b818d014a0b5c4d88377002a1dec06e82a7015103764d8818d06ee029416b893f0ef5029e052804713620ddc74d86bb0046) (ReplayFast.packedGroup 6 0x4e201cc1430aae0c5401580390a8224e465287970eea1f345b580658212023402d8063002e0dac0328d5c807333dc655848509a2006c3b98b2303c21ddc3ba80390ef1050e015814319f60e1c6ab8077163e0d9c5c38ca682870ecc015803f02c6050c4b584a501422c820b1c16f028502866dc84d907022a3c6f6871b1a5e0f14050818b0a6a15bc2b685470a921f7c0bb875c8287027449c8ca8827f071c77140398eae1d846d3803880bf03f40f240598056016402f8381028605c41d984910aae11141c5801b1c2e1ddc7088163125e0494569813f08062d120b1c38b0aae006c18a81751c8e301c557817302c505d65818c5302e701dc77841718286017c1c0836d00b20ecc2ab802b00362bec03b80ff02db3bc4625414380be0e0402c8557071600ac0a1849118ce1ddc708816d125e049420183b30036301c5a2416d98ce1de46d383810766033c000819f0aae006c6038ebd02c70e2c18a8b571c8e314a0a1c38106da0e2c015849706ce033c1d287790766369c07f8001067e312a07fc2770aae006c60682ed038a25c40f6405f80b200ac07f805f0286056e0288b1e828703fc6f3838b180e056c497814315b9017e6f380330f8a1ddc7088da500be04e42488795096a05740adcd2f180e056a0aec6490a1e04920adc38b062a32147238b5e827300cc67e8c310a8234bc1998c73096a0714632405f9bce155c02f815b194d03fe1c580ff09b225ac54783bb092e0e943bb877d1c2236f409c815d1d8e080c6978c07155905766f38ad91a5e3c3209cc38b092e04e41d240ff9bce155c02f803f01fe056c0288afa81ff0e2c24b83a50ef2369c3ba87611bce155c02f839f019e09d472e80010006056c1e8819f195629dc0c1878b00c606142fc809501420ffc1dc80fe82b7155c02f838b062a34bc60381491c8e2d5c4978b44829330544978c5280bf25d402f4059807e052402c816302ba056c0b4c16700a22ca20adc03f0056052402c816302ba136c24b8033019e0d5c6a4846b19f60eec63387770efe38444cd8ec702d90166015849702920e7c1c5805902d20e1c1c0815b074a2c043bf80771bf237cc010899b16de048c67080f91b7d05a624b838b02d213644b58a8f07760fe45908e170eee38447638e21157105a604e805116010166015803302d20e1c1c0815b003e0d4c4a48c0700b22dbc07c899c82d300ac0b4816f89b205aa0b6cd2f180e0ce4013898916a105ae6af8ea282d300ac019849706a6027400f83b31826173c4ee8ea309ca067c29e8d2f0a76208401382ed139d059e6ab8d4900ee0d5a0b2ccb506e22bfa0b1c387070232d20aeccb514f605320adc387070232a20aace111b7203d408084030a7e109431c80c4829300ac2688149092e0d9c7478b1f0eee0ef47088ec7180e2ada0a7c939140e05360548d568293027449c414783c200e2076c0ed00ba0bc4004414588022fac32f414387160c546f28b4f00ee00847238d7f1881050632484911c2e1ddc7088da5152d04fe03f8df9181d04f6252880a81c30c541c5849107521ddc200877f13361dd43b88683125e03e44fc812901c20554164413b80fe304a097c26f00f504b64b68aee825725b400441258c9237c208fc26f15c9045e4b681159d560022086c3bb1d8d033633a87b48073007400c880304da00e40668328814b152c052410783922d2a076c2ed01d9013e03b804e8203015c62440138026102a07fc0130da5030e00980c281e7004c0da40f1802633e2077c0131dd5039e0098e0881cb004c2b440dd802631a206dc0130edd035e0098d2a8183004c1bd40178026005a05bc6870949024600980211ac6381c77540258026016c15b805f1c0e0db40de8d0b05b216fc2e5802518d2024467084e2816b0f1c26a8c548163171468540af92fa0702015c3b31bfa02bc6a1802a8097100423c893d084900ae0158557003602bc0258bb7172e2f0c56080b11a9a2eea058c315016200f449a826f177a2e9c71584710efa0eaa058c54113f21ec41ad8ef1174d00ae057804b0162355c0158acb179e2fcc01080b517da16c427f817a816b0d3c54f40b181620dc42038bc0816302bc0258d57159502be0258077157a2b340578acb12ea2b040258077158602c45638e85157e071471c87771b4a167c6db40b1862a38e42a087770eea36944fc835b007a09bc55f40af809601dc4f7803f0153004c6b18e6307f201ac03381b5002e18d41db8eb6814f152c0f84075870a0e82025c3b30886012c03a80af01522e745d080b1062a38e43ba89f9014e11b2058cdfd174502a60258075015e02a40018dfd070200741c583150f8a1ddc3ba8da5018202c405a854113f238ac17d803d124602da05ac3811a5e2ecc0e286490aca12d405a40b18f8a0074060877d1b7a0e0401f8a2d17ce1da46978be301622eb426c819f038a315438d81eb078a071c31f40c187022fcc3b48bed0177136405ac12b00c502a66fe82b3015e0e0418a8ce30f8a067c3bb87751b4a02c405a80a913f238ac01e8923064a02de603807a8153338c0cf8973015102d64b98bec816325cc5f140af815e0e2c0588c87172d02c66fe80af062a1f143bb87751b4a02c4001801917822f0c3c589f91c560ffc01e8991174d02c6057831519c61f140cf87770eea36943ab8185096a0ca45e08bc313f2)))) (q (q (ReplayFast.packedGroup 6 0x32bc5de800d19220d34742807b05da2bf40068c91092e033c6ee877d0efe36f44cd8aba816b00fc05a82ff02de3a741cd834902e211ac72783c112f505be015800d02de2c2a097c01b02f6063c6578ca5177a37f46588eb1125e2ef46528491094a23dc374812f16d9063e0bd818f0702363c0c840b987020e6c1a4846b0f3200b41a184f31d2e00ec07283b109ee1f7431984a507ba1b844b680b8832300340158cc509222c2c25280cf1d46260c0cf827108d9063e03b80bf005612940068cc50922253a0c6c00d144a30720c5ca250535061e0a28de9084d05ee221817b030e25b41c081810c4e1caa0c3ccdb184e339c4b6807b0c9207144df41818cee34dc2708a8e82f7006c64e41798c5a1a3431780c082ef0c2c07689d0828f0e6c016867d071a120c3ba814706c21dc40e384e513c2116c1a34147873600b424183950cfa1df43ba83610e861dc42728733068e0d8c0a34135801a3022036c07d0d261c5c09a806c80c301e4030415582aa05dc35586a313d505de0aa89d90d3e27520bac48b09460552050cd63014102c613f80b081230a0404840a984fe02a2030c58700c100ee305803a815f0de40574173850212fa04fc2df013d05c61a4832e82d31224196416780562f1a037c02d00dd01c64f2807113cd059620784851ded058e4f489e70d3a27420aec15b002d02de37080b70db1056e04a818280e31a644f4406f873201bc03881f5073239240ee858d190105564f489e50d422742053c0a70755053e2528389128d053634b84a282972a7424a414787a21152082c4670b41029e3bb8e11028d01861c380a7020a0182053c387014d032e6a28ec2808f084414e401380262a22022cd49019625540228046829312844dc414788f221ea0a2c4030b01050e06183e0827b0d3c3a3413983561e8a08fc34f13b903fe0d28a66814306140c18ee1037902362b986630b6901ce03c8ec0807312440154025870201e40178072801b110c1d980390702014401283370142003456c85cf1bfa16e2006c0a100720e0419b8333096a009400681671a5e37f40328d4300d614fc04687c50eee36942b081c515d61e3463b408d964233fc0d2850d1aa900e6012800d00720cdc606808d00661f143be8dbd023e2bec03b80e11de200ac625817f038e1a141b980fe823f1e346fe8caa811b00e40128a7714ea0532012c0a100720234012838100a20cdc297802b09221f143bb8da51c22059c1c08d2f07160c5408f80231bfa01946a1806b0a7e0404556878d16c5047e3e28777070234bc1c583151bfa01946a1806b0a7e040455c878d172501ae0de80af00d60302012c315004a047c6098dfd00ca30543748b44823f2904106814c804b0e2c19b811f02720a0403b80e11de200ac09e892f14aa0194012413d803e3bd209cc11f0f8a1df46de838b066e0d5409c813d125e050c08d8d2f06da37f464c81bd1d7a16c40e3819f1ab226740f7814b1301050e572878d1bfa314a09ecb011bfa1e3465b4139866e32cc015411f84e636e40848557010202c66ab80a90a9602c2046c3370119003601c80a1066e00342978ca6821f38446d2802281c3044c041805a807313441d9801b026e00e419b800d0f3a155c0408a05029900e619b8137001a00ac1c58e171cc2155c0408db90212355c01c89ed0151031632487e106b5028619b8503011b32cc006405983b2018a006cdfd001900e61c58e170eee3844248835c8067006c654402382ba15e4101400d80b20e2c18a802b007212440118033011a02847238e770eea051426d8381001a24bc03d892300a22ad2050c02b0072008c019808d0142136c1c0802b071603144b5807718821e3c0708b90818b2b844978d2f15e50286681896b164d023663387750ec20e2c4bf84db0702003449780419a5e01ea019c55709220e2c18a8033011a15041d98e471cee24e43bb8e11008239bc75580a1014b047c55740a180ee04f2046c08d0766155c1c5801b182a2c0c0a480e100ee2dc4087805a811b32c42688b268067155c1c5831518ce1ddc70880330a820ecc723893900823aac737800319c6067c75e806516ad01066078b6d125e04ba019cc670ef2369c3ba87610eee1d5c2ab8491006632c41d98c1500ca03845b84033828e006a011c03900460e04019804102d20e04015849107160c544b584d9094a2a3c70b867f0eee38440468b2507aa0d7c47282fa808300cc01184db0082059c682404192d612940208b2c8067008c26d8381005600e4248803318ce1dfc4cd80a116a630fc6808d2f004e01947728b8e8143319c3ba87610eee38441c0849109b22a3c1dd8ec7011a25fc0328b8c811b124426c80a4808300fc0504023807200ac01f8041011a008c0b284d1029d008e248809d12722c0400f8077004502360158491071600fc63387770eea1d8413680c51aae023409c83f9096a050c53d80a882870064534413986ce32b2062c771062a24e4657840100ca2dbc5bf8100811b0e2c0158c670eee38440198491062a36e426980f502aa02343aa86391d4e03142d5853f094e0bec1a988c8811b0d9c0848b6c808301040468d57013a01dc595408d927232da020c08d0082319a046c367196100e601581430072136c046838102b60e04015896b1bda13642be84a5163a2a3c1ea867f0532277a046c38102de) (q (ReplayFast.packedGroup 6 0xf540a1894a809300540018cb300920174084813108fa0e3405a801b181a00b41cd8dff15a6033c1d287750efe1dc44cd87d5168a04a422b81970346055c1e8867b01ee0b9474b834700120d6429086650db104e613780088263110c5ce40b5826202d2024ccb30006005400d8c0b071a2e5c20c804915a639a43bb877f1c22266c099ceab128a00241378b448093006c0248c0a826300342218c1a825f003460d8479129d047e1dd811e8213110c61240b58036302a001c4430005024e47b8390810f086c0108217002e3ae45be40699d3a29ba020c4a902ed000e00180150082006c6548c9f071a01a45808cb3178239a43bf899b128a01945b7406980d2012464f4069993e003405e8c948083000c00a80930036010405a8bbb0f2e1dd43bb8683001a323c1ce802d1bfa005c65580870a8204240e28c4b04de2dac09487cd1b76216c07a805900d2204a084c7970eea37f465585410efa36f4441866b04ce12d45b5818504de067c5338c4a816b01e4760892d038a312a020c01b0126000c00a804107561ddc3418da50eea0e346fe8109005a005c043812f016a314c1378bc314022dc2097c1c5028238ac5e14109801a0e340158c97125e1504623826f16ce03ae094871e80830054049801b00060eac3ba8479008201e43ed8131129d02d62008479016903165b8814518a50106006801100f201045b3881313f2325a05cc55b0095029e1cc86f88127000c00a801b1936029c5dc8dfd1942024c18a8813110632340e2802d012e005c1378b690252216c03480ea812715041ca80b9038a025c1378b6901f2099c049878704c63b243aa40b98a820e5420088810ed60c0c25a8748814f01e47608097038a00445b48057080237f46508883072a1162020c07900223b0409c4003888602e4001801500820e041c68d2f004e14bc01580a7001a332470b877f08da266c0848ee516f10306297802a8173000c00a80410172350c0418de30696029c76d40b98172000c08c83d307363a74009c3c9002502e66358003002a010429784a508fa0e0405c8b2917da033c4c182251a5e009c3f882ed13a102e623e84a5070234bc01380b916422b2c1d580fd0efe26844cd81091dca2ae205cc47d094a259c06889ba814f11e42428be48007110c0018041114a0126252838900ee253a001c4430092010400a800309b231541dd800d08fa14bc25288f711ea278c0538b0902d600aa053c0a70ab22dca001c015008201241c0852f005612143cb800d0eee1dd43bc8da51b4e37f43ca84b51a5e02e40e28c5918ba3184200854117d6000c6ea8ae68007000c0038b728173003433585651996192463040ad92de3152045c08b0af20312024c44300820e042978389005a0e6c00a838d07521ddc34184a511ea23dc05680b91bfa018c4dd80f5002e071404383b51b760d1c4ef84e5009231dc4918b8a817334bc0c88bac815b23dc47a838d07521ddc7088775080239bc739853f015a11b44dd80f5025d02b61c0839b0182363c6fe8acd17ea2fbc03181c1037a075c0d280ad0d2a26b205ac4a511ea23dc7394049887a1ef2020c015008214bc4bb8bdb07022c6405a8cbf12fe1d9c132829b0092337a05ac3811b1e33b40d280cf00021bbc13280490886337a024cd2f00be025a020c52f002a010405c8049016a04cc1e4845d14560e6c0094133870212945ea84771a5e064404b40b5816a0f2405a8015008202e40248e9d0736010c009c33518aa13343578381023a2c446b28012816b005424084a508da26ec08d81c5012d01261ab846b0cfe276c05a870f009104be2ad87548173005403b8d4d094a253c240847717a902d61ea8166808331ac02040a1808602e2020c041002a14bc26c829b01420e0405a8cbb02ce033c697809705da054205ac381151e0eec4bf83d50ec61d9c70887851a5e025c05a8bd5023f100423b8649084102d6067848107f502861c08a8f0cfe2c1c1ea829b158a120425289de80f725ec0604041827a0bfc0208bd5069e0054024c4a509022772020c01508ee129408f4015809200540bd8049187229340e7805d0082052461c8c2f00820e04244802f00f632e4708814511322d32020c443173e0e0461781650f721ddc7088da500460102024c0a102e20284024817b001a006c03c80111bae32444098e4916da32943748dc2814314bc0244075876a005a024c0b502f601245f48d01031a0582024c0b500ea0284024813302f6006c57e812f194a3a1403d80ff1b7a1df471c8dfd196104be0d287b909221ddc3bc8e111b4a369c77d800100f6031c055810b07763b1c5b640a180362ef2024c07502f602d424b804902de3a1403d82ed075a37143be819f1b7a05fc0e380a0809312940978049032201ea024c9dd00923af20c6c0771bfe04ba03ac17b031e28bc01f818d08ea0e2419a8a290fce01d20c8c1c51375063e24b818d88860e0425289bb038a01020b0c967164904ce00d8cac81d703ac0dd40b58266375c05a413382f604cc0b88381001a363c6674133831a05ec05a801b194a01e40068c910fb604cc016839b102600445b686e9091232c44a784f51d6605841a383b50dd5063629780b482e3006c65740b582f602d402e8171031a00520b8c03f002a02e40068c1c82df0714742807a825f12941c4894e816b05ec00d812f016a) (ReplayFast.packedGroup 6 0x2f9c1768ddd019e125c3bf899b1d3d008e1c78659096a00b474e8557010202da00cc4890049002e002801b001227dc054400988860ecc002801b019a0ecc002801900162e740258c2f04e6002408384050045012e1398c070161002e00283b3019a03540b28273001207240a180190cce02cc1d287770eae0ca425a83870a96002c2b98b4d0c72012a06ac0cd0766001413980090032301c0a18168819b0ecc0028137003502de6b18189043203ba059c38f071a30ea005c313074a1ddc708840314b60402002c0050766002c56c8def15a500166fe80b30766002c6068e85001229040028c13015302a46ab40059bae2e5c067800d181230541c78e39000a1ddc34180b70faa03345a284bb181d02de71c877f1336125c05b8ccc819b38e43bf899b0efa1d0c24b80cf001a30241cd838f0faa2d1407b81530246278409f8e04816f03d409080ed02b102ce6fe8443016502d62d880130d2e0df40bc84a902aa3a1418540b38766002c05a8c33026e137c4a68db9173a125c1d680cf0ef2369c0598000816b30d40068c1b0702363c2ab8e390b6202d46178147002502d60068c1b0702363c6188e390efe266c3bc87831b4e0e6c0168ea1173a125c067800117b21bc40e389e10246054c07a846c8143003457b405d892e2b0201bc00d1619009623e8b1c8047121409480f7006d002e1d9800b15a6008c3338adf0912009455583ad0eee38440a2812a804b301c0128adb0cce2b7c2978479071a0424095402595b6199c56f8011157a0e3408a8e7080470ecc0058ad315c20e3c4fa89f1001a2b540118aab00ae009456f854100ba2b6c7508abd0912028202ec52f01d62af2012cae1025e008e0088abd0912009456f8e770eee38446d28023027100960068ad5073603ca005c3b30016017409a800d004a00ac095866700fa307a02ec00b076604d41d9800b001a017461040a18212023607c80d480bb003470e8b4708060e3c2448e690eee1dfc7088683133614bc01580f9000a1c0c21280e304fa04aa005c08d0766002c3338c13073600b424480a11d422e5c6038b45016a13d41a383d11ba603e420180cf08321ddc3bc877f1c221e0c4cd8297084a0ff4381805d0c72183417285a9016d02d61d9808d01423a845cb8c07168a100c06784890016199c60983590f723a5c3bb877907a238446d3878307f604941dd80ab001102861d9808d0912002c3338c13181e0eac3bb87750efe38443b8899b014201e40998b96814310041c6839b005a1f6c76c812306b202d427a8ed0801702341d98c15071e28fc51d848901422e5c0678e170eee1dfc7088683133603346038b4500ae100c07c870302a61094160800501c609f4004827300c2304a002c005001624da066c08d076630541c780a1172e385c3bf899b181e25143ea8b448143305403c80111d422d146078057022604dc6098ec1001203ec06f408d876637f404683490b1e13cc74b839b0832073c2978117086a0e043cc846b0076039406d834908d60f142c787990a26145474b84a507ba0284009880f081102b606d84c4811b023429787d5025616c408b839b005a050c1d687770ef21dfc7088da51b4e1e0c4cd810317422d4461f8c430e06033c201838f0002054c056842517b2048c266828d13c213ec4de408d8faa05041cd8e9d039e0234066414381fa03ec01e4141883214bc0b2839b094a0e0409885b100261a5c0bc813d80e22564494816280e3004c34b84a502ea01c418582af08d904c63ea812f84e602c208bc419022d03ce6dc8c7901e502361bf854b162e1b6c264808c822f1244397410f829a253a084c3a90eee38446d281038046051401e40df88f2192420c8705108a210442586c9094503666c980b481ab1c7c0938060819b152c1cb80af1af102f61e28494806f033c0a987070e121a0c6d3803701bd02d61c68479130d02ce0cf8a98812713340a58a9480fb12443dc810f0eed01862a08403071e39dc1c887770eea0c6418b8e11151610946b486470c7a1d02022c15d00b5005600a80611b0a01f400a80450b61020e1cb80da80a719242448052809b2574026407d817a01f400a80d50042386c1a88db080c3008403e80d51c350056030801480db123c2418cf4802b229400a405380a602cc1b1868b07450056041800d080e005405e869714de01f46c68173192201b42e38c968107020c2038c0a8107024c04187af06d6035439280151d82044c66f8697012e19d41778645134a275c07d8b830206057c2f1409381063b0404180150e4a1a5c06680968093192418a840302021cdc3b18787030d00566c68013008a0362009c013000600542218c2900922e841c68c33082e024c56f8e690efe266c4a28e1d16a1024e20b8093017e307a049c00d1851012629784168027000c6598049012602d40e7839b1d3a02fc00940b59bfe0a6a049c049070232cc0018015016a0e340b284a50126042405f811715b20e943bf899b1a5e00240328b4b01ee068a08bc38d1c2e1ddc7088116822b38447558138821300341c68c1b02122b5473487770efe38444cd8eab128a00241378b46821301dc0974093894a05941c6802b173a00b42008e690eea23d43b8809316ea2e8a05ac049070232cc00180151736309423d84a5016a2b5c70e8b49128a1c1c7088d2f022902d605f80771832))) (q (ReplayFast.packedGroup 6 0x1c9400f8b971d0a002400585b0801f004c007801f000202140028351029e0384000400f800a0d440008089001e303c5208c090eca013c60a401f81a6000200cc34d0055004e001801b0006110c1cf8005003200340348001004200540098489007e0eb43bf899b1c3201dc6f9802902460134063815301ea016a00cc0190026000400a8df900ee3bc40028ba704a6071402940198002005401f8005148200841cf8e1900ee00a44ae80448027000400a8005177630346e68ddd001a1dfc647899b072e37e403b8df316d6048c70a816c801f00140068c928013000400a80130d2e1264020400592ee0002001c07f000300240008019014237f400480190002003c0018dd71581000e00780090032000400f8afd090a00b41cd80030aae00140f08b03006e004c2d8854d07a20e3c3cb87750ee2115c557840d0eee36943be8dbd070a029408881c502fe335c0e3863917a2278200fc01f0012000400c8ea100b9007e0008009000a0064001800f003e07147428ae4803f002400c80011606000c73b87771b4a335c31c838516063a145728739160a04743e5400f8012000400c8afb09120064004800115f6003c00f802300f2280a011c00f00f2000c004801900022c0c2a08afd08020e6c016800503c2155c3ed83bf024619f400985b10a9e0f44012401f805a0064004800115f6012c007c019001200040078dfd1605003e00c8009000a000456089fd00060e3c73b892f0eee1dd4341800f0149006600c8dfd0002003400f84431611007e244800d00022c3c73f89ff00060ea403187770eea2b9c341802f04de2b0c558800f81f2003a00cc031004637f41c085030736000c004800503c2155c2d880130d2e05e400c8119016900660018557001200140f080130d2e000400c801f000d003e1c7854100ae08240308127001d00c601883491bfa00045958e390eee369422180011656000c0048005163e38ac09640318e463a5c1cd802d07022acc3cc846b068a036c01d4007821e004a000cdfd0066000c2ab8031001200140f085b1001a00e46498355192e069471c89490eee1df43ba877900f236f46d3816701fe000462380c71d0a323c085800716cd00e6019829b006600e42978009000a00340b38967001200140068167071e0e040188003198e24bc6978c5c807300cc006800319960304006807d12da3182019c4430006155c0188009000a07842d8803306b21e9c74b858f00f2139464480950de2071c4f084611b9e2772019c39b0006155c0188009000a07842d883810046004c34b847f094605e419e80cb00f201c2011c02d15660e0474e8022800f0e3c001854100120014201810117d6001c6ea40319bfa00240068033007200c40464039831600ce004800d010200c464b8039191d00c6018802d00ea00ca018c44300da0e5c016803109ea029c2a881db020a0b52018c08b00da3a8401f8e9d00120014001809500623734049819f096600cc0c283d9096a135c33585d3038a0324625403180da3a8401f8e9d005a00240028003124a1ddc6d28e2b00622e9c7518017033e060c0ad821901de0162018c06d1d4200fc74e802d0066030c4c280ef00622a0a04ac009000632ac5e18dcf1ba61ddc3bc8e111b4e301c0628b71021a02aa049c0090145022e0368ea1007e3a741cb83810692124c05e80ac80db37f4004800d00da022c046cc97001a375c0b38e8500120014006800303c23a047518d3d0601022e6f7806d9bfa00240068081191e01b464b4039871e0024002800d03c2000c01c807900223b045b38c471d02015c20187ff08b100e61c780030a820024002800d14da29ac0b38039125e311c1378b6700ae0232036c0030a820024002800d1ba61ddc6d2835b188e01b4039802a80db00246e987791b4e1ddc7088489001a301c055810d16cd018e0018009000a0ea43bb8e111b4a022a01bc38f028e1c32001c00300c601b401b406381260024002806d001a000c66981a5192a018c6a1409380120034001806d192a02061c080ba80db02740048003001a2d4c53780a880c701e4751802a809701e471340238106024c0314003800600240988b011bde04c40018b2100122c041c0800503c2363c6fe8b2d0b62350c1c780791596385c02580231649012e004800302620204580401f894601e409e40038886012c6a18079070237f4004800503c204c400f85b107360254001869700da05e425389bb01a20bd44e8895900e10256025808188da0e040168e9d0102020c049c09301b9012e00481311bfa32dc71c8009000a007c0988cb5034a37f465b87790096369c7508ed70001007e2218c6b003d00ce016839b1d2e0d1c29185170309007e0048005026237f465b81e1006602c409880091bfa32dc00f802d002e3a840598e391782067c3bc80cf0306369c0788099012a02ac032825312c902ce7508ea3178102c6657804b0755028e7518bba8097007c0f08caf0047051c001400b9d0a0e641c2855101ce2bd405740098012083c1d9800a8013110c13981c9001a008c0048ae716122ac407d84030cce39fc09b802b1c3e385a012c0d907550026004800d0cce009454980a8804b0e3c0518658801309cc004839b1cc6358c06b82d91ac1008e0168e9d0aae02046b180b70cce0c8c26987c9096d002613980230012199c09b8dad18ee) (q (ReplayFast.packedGroup 5 0x94137805b001e03e46838ebd00b2162403380ef01d2258a003c01b12da009a001c273000300040248015091a010400d804500960e04038803b041a0174032800b1a86015c201814500d61e1c4bd878b011e3744003400180920004036801b00ee00847038ee71a86008c077400180ba012400080fd0036005c01a8065003a350c1c0806b0a7e154c2aa8003003201a400480290019000e1c080fd003e000c027401f819e017c38387091b4a369c715858500c60f4c0288a9d1c49005e02e80490002006c016839b1d3a010c0328017015e023c00e838100e201ea00ec0fd0062007c001c1c5008d000600d805d00aa013401381930c920e040008077017e1e3c01a8167007a0c542c9400180ba00bc3d8876100aa01342a0800300a6013401a8167003a25fc01b8c07007a015c000405380ba00bc3db8d2d0036009c1c0804d0c92064c1cd80530b6201e44df405387021174029834900de11ac08f803680930e1c2a58d57039201aa017c0551c560132008c073026e017429780108053007402b80488023006c015801f008a00c40088e2b0c92003c3d887b700ae100c07d8d2d0f16109401784771d4200a203ec5b11bda136414c40479c561924176807d0f6e067c3f58047030501f671582ed0a3101e607281808003017420c803d0002012203ac281010d01c62e185bd0b8216fc1e68a8880df0d241988493010605f2000c001035901b600084f080d30004678406380022a8a030c00115350176000809680ab00045ee4053800228aa028c00119d9013e0008b18809b00045ed404b800230a2022c001181501060008c2a807f0004612403b8002291a01cc00119bd00de0008bd68067000457c40318002327a017c001191900ae0008c9a8053000464e402780022ee2012c00114e1008e0008a72803f0004650401980022c6a00ac0011735004e0008bd4801f00045b4400d80022e12005c001169100260008cc0800f000460c400580022c4a001cac50003000c26880008007001400680690006024400040038002101c0028003000e00040f080151782003464a849700ee1f6c6ee81230efe266c0048ebf1de2009a004c003000a00046ff8ca8800f0014001813b0001000e0098003000e00640058009001d006603b800080130db40e08001036e061426384d70306016c152809b00aa0cac004400f80a20002005c001002a0062003c001080e004c00280010016078400a803f001a003c1c4807700d2001c2d88d4b009e395c0ee835100de06cc04f400f9bfe0002005c013000a0004007800b000600540b28c0f181a129403b880b101a016c49580f501722dca005c001000a) (ReplayFast.packedGroup 2 0x6fe844307660044000800300ee0dc400d8d430055000e001801b005625b4001801b005600e401f805d038a004c1768005019e01f44b482eb136d000e03080a88003004400389770006001c00d8001004601d2003c00112da00040018007003600cc067811b0046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24567 : (runProg 6 (evenMask 217) (s24567,get4 s24567 0) p24567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h36 h38 h44 h56 h70 h71 h74 h82 h85 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u85 (R u82 (R u70 Z1127 70) 82) 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s24567 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3996 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1247,Z5996,Z1247,Z1247⟩,⟨(R u37 Z2278 37),Z7639,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u71 Z387 71),(R (R Z4353 u56 56) u86 86),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1506,Z6559,Z1506,Z1506⟩,⟨(R u44 Z2442 44),Z7726,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3234⟩,⟨⟨(R Z694 u10 10),Z4676,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1646,Z6845,Z1646,Z1646⟩,⟨Z2646,Z7843,Z2646,Z2646⟩,Z3463⟩,⟨⟨(R u82 Z924 82),(R (R Z5017 u36 36) u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 (R u70 Z1938 70) 101),(R Z7372 u104 104),(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,(R Z2830 u56 56),Z3726⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z1377 27),Z6312,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),Z7658,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z504 74),Z4472,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1529,(R Z6618 u104 104),Z1529,Z1529⟩,⟨Z2477,(R Z7746 u104 104),Z2477,Z2477⟩,Z3271⟩,⟨⟨(R u70 Z717 70),(R Z4744 u8 8),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6871,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2681,Z3547⟩,⟨⟨Z995,(R Z5174 u56 56),Z995,Z995⟩,⟨(R u101 (R u71 Z2000 71) 101),Z7431,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2858,Z3776⟩⟩,⟨⟨⟨Z174,Z4163,Z174,Z174⟩,⟨(R u27 Z1397 27),Z6456,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2380,Z7683,Z2380,Z2380⟩,Z3172⟩,⟨⟨(R u91 Z557 91),Z4548,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1559 27),Z6783,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2567 u18 18),(R Z7774 u104 104),(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3300⟩,⟨⟨(R u71 Z770 71),(R (R Z4849 u8 8) u36 36),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1813,Z7305,Z1813,Z1813⟩,(R u37 Z2703 37),Z3596⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),Z5529,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨Z2148,Z7450,Z2148,Z2148⟩,(R u121 Z2933 121),Z3823⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u86 86),Z4248,(R (R u70 (R Z297 u69 69) 70) u86 86),(R (R u70 (R Z297 u69 69) 70) u86 86)⟩,⟨(R u91 Z1430 91),Z6522,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,Z7703,Z2415,Z2415⟩,Z3198⟩,⟨⟨Z642,Z4612,Z642,Z642⟩,⟨(R u91 Z1597 91),Z6827,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2587 82),(R Z7806 u104 104),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3316⟩,⟨⟨Z810,Z4910,Z810,Z810⟩,⟨(R u37 Z1881 37),Z7350,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R (R Z2776 u38 38) u56 56),Z3642⟩,⟨⟨Z1201,Z5829,Z1201,Z1201⟩,⟨(R Z2221 u108 108),Z7474,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2953 57),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4012 u8 8) u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6020,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2307 101),Z7643,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u1 Z417 1),(R Z4368 u86 86),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1511,Z6589,Z1511,Z1511⟩,⟨(R u44 Z2446 44),Z7731,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3246⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4692,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1655,Z6850,Z1655,Z1655⟩,Z2656,Z3471⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),Z5108,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86)⟩,⟨Z1958,Z7385,Z1958,Z1958⟩,Z2836,Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z1381 91),(R Z6319 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2355 u38 38),(R Z7664 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z4500 u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1536,Z6764,Z1536,Z1536⟩,⟨(R (R Z2486 u104 104) u108 108),Z7756,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3280⟩,⟨⟨Z728,(R Z4792 u8 8),Z728,Z728⟩,⟨(R (R Z1735 u36 36) u38 38),Z6878,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2686,Z3564⟩,⟨⟨(R Z1013 u18 18),(R Z5269 u36 36),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7435,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2890,Z3787⟩⟩,⟨⟨⟨Z186,Z4180,Z186,Z186⟩,⟨(R u27 Z1401 27),Z6470,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2386,(R Z7689 u104 104),Z2386,Z2386⟩,Z3178⟩,⟨⟨Z570,(R Z4561 u36 36),Z570,Z570⟩,⟨(R u27 Z1566 27),Z6788,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2573,Z7784,Z2573,Z2573⟩,Z3304⟩,⟨⟨Z780,(R (R (R Z4864 u8 8) u36 36) u56 56),Z780,Z780⟩,⟨Z1847,(R Z7335 u104 104),Z1847,Z1847⟩,(R u101 Z2734 101),Z3613⟩,⟨⟨Z1155,Z5636,Z1155,Z1155⟩,⟨(R u74 Z2161 74),Z7455,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2938 121),Z3835⟩⟩,⟨⟨⟨(R u71 Z334 71),(R Z4276 u36 36),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R Z1469 u21 21),Z6532,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2429,(R Z7708 u104 104),Z2429,Z2429⟩,Z3202⟩,⟨⟨Z654,Z4632,Z654,Z654⟩,⟨Z1614,(R Z6831 u104 104),Z1614,Z1614⟩,⟨Z2606,(R Z7810 u104 104),Z2606,Z2606⟩,Z3351⟩,⟨⟨Z815,(R (R Z4962 u56 56) u86 86),Z815,Z815⟩,⟨(R u101 Z1890 101),(R Z7354 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2791,Z3649⟩,⟨⟨Z1212,(R Z5849 u56 56),Z1212,Z1212⟩,⟨(R u44 Z2227 44),Z7480,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2973 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4032 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,Z6235,Z1307,Z1307⟩,⟨(R u101 Z2316 101),Z7648,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3074⟩,⟨⟨(R u74 Z486 74),Z4412,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1518,Z6594,Z1518,Z1518⟩,⟨Z2450,Z7736,Z2450,Z2450⟩,Z3260⟩,⟨⟨(R u70 Z706 70),Z4708,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1659,Z6855,Z1659,Z1659⟩,(R (R Z2673 u36 36) u56 56),Z3508⟩,⟨⟨(R u27 Z945 27),Z5141,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1969 37),Z7393,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2841,Z3749⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4112,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1385 91),Z6336,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,Z7674,Z2367,Z2367⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z522 27),(R Z4516 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1545,Z6770,Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z7761,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3291⟩,⟨⟨(R u71 Z752 71),(R (R Z4828 u8 8) u36 36),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R Z1760 u66 66),Z7296,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2690,Z3572⟩,⟨⟨(R u82 Z1028 82),(R Z5447 u86 86),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u121 Z2093 121),Z7441,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z2908 u104 104),Z3810⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4192,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u91 Z1422 91),Z6482,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2398,Z7694,Z2398,Z2398⟩,Z3183⟩,⟨⟨(R u44 Z585 44),(R (R Z4576 u36 36) u56 56),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1580 91),Z6818,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2579,Z7789,Z2579,Z2579⟩,Z3308⟩,⟨⟨(R Z798 u8 8),(R Z4886 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7340,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u101 (R u85 Z2742 85) 101),Z3619⟩,⟨⟨(R u85 Z1178 85),(R Z5734 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2170,Z7459,Z2170,Z2170⟩,(R u121 Z2944 121),Z3859⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4300 u56 56),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u85 Z1482 85),(R Z6538 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2433,Z7718,Z2433,Z2433⟩,Z3206⟩,⟨⟨(R Z669 u69 69),Z4652,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1622,Z6836,Z1622,Z1622⟩,⟨Z2619,(R Z7815 u104 104),Z2619,Z2619⟩,Z3357⟩,⟨⟨Z819,Z4983,Z819,Z819⟩,⟨(R u101 Z1895 101),Z7360,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2803 u86 86),Z3666⟩,⟨⟨(R (R Z1227 u8 8) u56 56),Z5981,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2235 44),Z7485,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2977 121),Z3891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4044 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z6302,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2329,(R Z7652 u104 104),Z2329,Z2329⟩,(R Z3102 u108 108)⟩,⟨⟨(R u74 Z495 74),Z4436,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1524,Z6600,Z1524,Z1524⟩,⟨Z2455,Z7740,Z2455,Z2455⟩,Z3265⟩,⟨⟨(R u70 Z712 70),Z4724,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6860 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2677,Z3515⟩,⟨⟨(R u91 Z979 91),Z5146,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1996 101),Z7425,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2854,Z3754⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4148,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1391 91),Z6452,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2374,Z7679,Z2374,Z2374⟩,Z3158⟩,⟨⟨(R u91 Z546 91),Z4532,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1551 u86 86),Z6776,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2553,Z7768,Z2553,Z2553⟩,Z3295⟩,⟨⟨(R u71 Z761 71),(R Z4835 u8 8),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1782,Z7301,Z1782,Z1782⟩,Z2695,Z3579⟩,⟨⟨Z1040,(R Z5462 u86 86),Z1040,Z1040⟩,⟨Z2112,(R Z7445 u104 104),Z2112,Z2112⟩,(R u57 Z2914 57),Z3816⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4228,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u91 Z1426 91),(R Z6502 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,Z7699,Z2406,Z2406⟩,Z3193⟩,⟨⟨Z608,Z4592,Z608,Z608⟩,⟨(R u91 Z1590 91),Z6823,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u82 Z2583 82),Z7796,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3312⟩,⟨⟨(R Z803 u8 8),(R Z4896 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1870 u104 104) u108 108),Z7344,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2758,Z3635⟩,⟨⟨(R u85 Z1189 85),(R Z5749 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2207,(R Z7464 u104 104),Z2207,Z2207⟩,(R u57 Z2949 57),Z3864⟩⟩,⟨⟨⟨(R u71 (R u70 Z381 70) 71),(R Z4328 u86 86),(R u71 (R u70 Z381 70) 71),(R u71 (R u70 Z381 70) 71)⟩,⟨Z1501,Z6554,Z1501,Z1501⟩,⟨Z2437,Z7722,Z2437,Z2437⟩,Z3210⟩,⟨⟨Z675,(R Z4660 u56 56),Z675,Z675⟩,⟨Z1628,(R Z6840 u104 104),Z1628,Z1628⟩,⟨Z2641,Z7836,Z2641,Z2641⟩,Z3446⟩,⟨⟨Z823,Z4991,Z823,Z823⟩,⟨(R u101 Z1901 101),Z7367,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2817,Z3691⟩,⟨⟨Z1236,Z5986,Z1236,Z1236⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7634,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u121 Z2981 121),(R Z3980 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4000 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1248 u86 86),(R Z5999 u104 104),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u37 Z2285 37),Z7640,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u70 Z390 70),(R (R Z4355 u56 56) u86 86),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1507,Z6560,Z1507,Z1507⟩,⟨Z2443,Z7727,Z2443,Z2443⟩,Z3236⟩,⟨⟨(R u74 Z698 74),(R Z4680 u56 56),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1651,Z6846,Z1651,Z1651⟩,⟨Z2647,Z7844,Z2647,Z2647⟩,Z3465⟩,⟨⟨(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R Z5038 u56 56),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86)⟩,⟨(R u101 Z1939 101),(R Z7374 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R Z2831 u56 56),Z3727⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1378 91),Z6316,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),Z7659,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4476 u36 36),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1530,(R Z6620 u104 104),Z1530,Z1530⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7747 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3274⟩,⟨⟨Z724,(R Z4771 u8 8),Z724,Z724⟩,⟨Z1712,Z6872,Z1712,Z1712⟩,Z2683,Z3548⟩,⟨⟨Z1006,(R Z5187 u56 56),Z1006,Z1006⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7432,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2886,Z3780⟩⟩,⟨⟨⟨Z176,Z4164,Z176,Z176⟩,⟨(R u27 Z1398 27),Z6458,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,Z7685,Z2381,Z2381⟩,Z3173⟩,⟨⟨(R u91 Z558 91),Z4552,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1560 27),Z6784,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2568,(R Z7775 u104 104),Z2568,Z2568⟩,Z3301⟩,⟨⟨Z773,(R Z4856 u8 8),Z773,Z773⟩,⟨Z1814,Z7332,Z1814,Z1814⟩,(R u37 Z2708 37),Z3599⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5591,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u74 Z2150 74),Z7451,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2934 121),Z3824⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86),Z4252,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86)⟩,⟨Z1447,Z6523,Z1447,Z1447⟩,⟨Z2418,Z7704,Z2418,Z2418⟩,Z3199⟩,⟨⟨Z643,Z4616,Z643,Z643⟩,⟨(R u91 Z1598 91),Z6828,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2588,(R Z7807 u104 104),Z2588,Z2588⟩,Z3326⟩,⟨⟨Z811,(R Z4911 u36 36),Z811,Z811⟩,⟨(R u37 Z1885 37),Z7351,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2777 u38 38) u56 56),Z3644⟩,⟨⟨Z1202,(R Z5839 u56 56),Z1202,Z1202⟩,⟨Z2222,Z7475,Z2222,Z2222⟩,(R u57 Z2954 57),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4021 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6024,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2310 101),(R Z7644 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4380,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1513,Z6590,Z1513,Z1513⟩,⟨(R u44 Z2447 44),Z7732,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3247⟩,⟨⟨(R u74 Z703 74),(R Z4696 u56 56),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1656,Z6851,Z1656,Z1656⟩,Z2662,Z3472⟩,⟨⟨(R (R u82 (R Z935 u66 66) 82) u86 86),Z5127,(R (R u82 (R Z935 u66 66) 82) u86 86),(R (R u82 (R Z935 u66 66) 82) u86 86)⟩,⟨(R u37 Z1959 37),Z7386,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2837,Z3745⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4096,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z1382 91),(R Z6320 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2356,(R Z7665 u104 104),Z2356,Z2356⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4504,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1538,Z6767,Z1538,Z1538⟩,⟨(R (R Z2487 u104 104) u108 108),Z7757,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3283⟩,⟨⟨(R Z746 u7 7),(R (R Z4806 u8 8) u86 86),(R Z746 u7 7),(R Z746 u7 7)⟩,⟨Z1750,Z6879,Z1750,Z1750⟩,Z2687,Z3566⟩,⟨⟨(R u82 Z1018 82),(R Z5307 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z7436 u104 104),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z2896,Z3789⟩⟩,⟨⟨⟨Z187,Z4183,Z187,Z187⟩,⟨(R u27 Z1403 27),Z6474,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,Z7691,Z2388,Z2388⟩,Z3179⟩,⟨⟨(R u44 Z574 44),(R Z4564 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1570 27),Z6790,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u82 Z2574 82),Z7785,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3305⟩,⟨⟨Z789,(R Z4876 u8 8),Z789,Z789⟩,⟨Z1848,Z7337,Z1848,Z1848⟩,(R u101 (R u85 Z2736 85) 101),Z3614⟩,⟨⟨(R Z1173 u7 7),Z5656,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u74 Z2162 74),Z7456,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2939 121),Z3841⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4284,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1470,Z6533,Z1470,Z1470⟩,⟨Z2430,(R Z7709 u104 104),Z2430,Z2430⟩,Z3203⟩,⟨⟨Z656,(R Z4636 u56 56),Z656,Z656⟩,⟨Z1617,Z6833,Z1617,Z1617⟩,⟨Z2613,(R Z7811 u104 104),Z2613,Z2613⟩,Z3352⟩,⟨⟨Z816,Z4980,Z816,Z816⟩,⟨(R u101 Z1891 101),Z7356,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2800,Z3661⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R Z5870 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2229 44),Z7481,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2974 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4035 u8 8) u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1330 u10 10),Z6236,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2317 101),Z7649,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u74 Z488 74),Z4416,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1519,Z6596,Z1519,Z1519⟩,⟨Z2451,Z7737,Z2451,Z2451⟩,Z3262⟩,⟨⟨(R u74 (R u70 Z708 70) 74),(R Z4712 u56 56),(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6857 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2674,Z3509⟩,⟨⟨(R u27 Z954 27),Z5143,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1970 37),Z7395,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2843,Z3750⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,⟨(R u91 Z1387 91),Z6341,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,Z7675,Z2368,Z2368⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z524 27),Z4520,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1547 u86 86),(R Z6771 u104 104),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2537 u81 81),Z7762,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3292⟩,⟨⟨(R u71 Z755 71),(R Z4829 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R Z1761 u66 66),Z7297,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2691,Z3574⟩,⟨⟨(R u82 Z1029 82),(R (R Z5454 u36 36) u86 86),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u121 Z2096 121),Z7442,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z2909 u104 104),Z3811⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4212,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1423 91),Z6490,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,Z7695,Z2401,Z2401⟩,Z3186⟩,⟨⟨(R u74 Z593 74),(R Z4580 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1584 91),Z6819,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u82 Z2580 82),Z7791,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3309⟩,⟨⟨(R Z799 u8 8),(R Z4891 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7341,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u101 (R u85 Z2745 85) 101),Z3620⟩,⟨⟨(R u71 Z1184 71),Z5736,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 Z2172 44),Z7460,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2945 121),Z3860⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),Z4304,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u85 Z1493 85),(R Z6540 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2434,Z7719,Z2434,Z2434⟩,Z3207⟩,⟨⟨(R Z670 u69 69),Z4656,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1623,Z6837,Z1623,Z1623⟩,⟨Z2623,(R Z7817 u104 104),Z2623,Z2623⟩,Z3359⟩,⟨⟨Z820,(R Z4987 u56 56),Z820,Z820⟩,⟨(R u101 Z1896 101),(R Z7362 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2804 u86 86),Z3668⟩,⟨⟨Z1232,Z5982,Z1232,Z1232⟩,⟨(R u44 Z2236 44),Z7486,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2978 121),(R Z3934 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4048 u8 8),Z88,Z88⟩,⟨(R u82 (R u74 Z1350 74) 82),Z6309,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2341,Z7654,Z2341,Z2341⟩,(R Z3103 u108 108)⟩,⟨⟨(R u74 Z497 74),(R Z4456 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1525,(R Z6608 u104 104),Z1525,Z1525⟩,⟨Z2464,(R Z7742 u104 104),Z2464,Z2464⟩,Z3267⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4728,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6861 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2678,Z3539⟩,⟨⟨(R u91 Z980 91),(R Z5150 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z7426 u104 104),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2855,Z3756⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4152 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1393 91),Z6453,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2376,Z7680,Z2376,Z2376⟩,Z3160⟩,⟨⟨(R u91 Z548 91),Z4536,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1552 u86 86),Z6777,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2558,(R Z7770 u104 104),Z2558,Z2558⟩,Z3297⟩,⟨⟨(R u71 Z764 71),(R Z4836 u8 8),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R Z1786 u36 36),Z7302,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2696,Z3589⟩,⟨⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R Z5490 u56 56) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨Z2117,Z7447,Z2117,Z2117⟩,(R u57 Z2929 57),Z3818⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u86 86),(R Z4239 u56 56),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u86 86)⟩,⟨(R u91 Z1427 91),(R Z6504 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2407,Z7700,Z2407,Z2407⟩,Z3194⟩,⟨⟨(R Z616 u108 108),Z4596,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1591 91),Z6824,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,(R Z7803 u104 104),Z2584,Z2584⟩,Z3313⟩,⟨⟨Z807,(R (R Z4899 u8 8) u56 56),Z807,Z807⟩,⟨(R u37 Z1878 37),(R Z7345 u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2762,Z3637⟩,⟨⟨(R u85 (R u71 Z1190 71) 85),(R (R Z5764 u36 36) u56 56),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R Z2217 u108 108),(R Z7465 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2950 57),Z3866⟩⟩,⟨⟨⟨(R u71 (R u70 Z382 70) 71),(R (R Z4329 u36 36) u86 86),(R u71 (R u70 Z382 70) 71),(R u71 (R u70 Z382 70) 71)⟩,⟨Z1502,Z6556,Z1502,Z1502⟩,⟨Z2439,Z7723,Z2439,Z2439⟩,Z3211⟩,⟨⟨Z681,Z4664,Z681,Z681⟩,⟨Z1629,Z6842,Z1629,Z1629⟩,⟨Z2642,Z7837,Z2642,Z2642⟩,Z3454⟩,⟨⟨Z825,Z5005,Z825,Z825⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7368,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2824,Z3692⟩,⟨⟨Z1244,Z5988,Z1244,Z1244⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7635 u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2982 121),(R Z3984 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4004 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6008,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),Z7641,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u70 Z391 70),(R Z4360 u86 86),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1509,Z6578,Z1509,Z1509⟩,⟨Z2444,Z7728,Z2444,Z2444⟩,Z3237⟩,⟨⟨(R u70 Z699 70),Z4684,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1653,Z6847,Z1653,Z1653⟩,⟨Z2649,Z7849,Z2649,Z2649⟩,Z3469⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),Z5066,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86)⟩,⟨(R u101 (R u70 Z1940 70) 101),(R Z7375 u104 104),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,Z2833,Z3729⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4084 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1379 91),(R Z6317 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),(R Z7661 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4480,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1532,(R Z6626 u104 104),Z1532,Z1532⟩,⟨(R (R Z2483 u104 104) u108 108),Z7754,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3276⟩,⟨⟨Z725,(R Z4776 u8 8),Z725,Z725⟩,⟨(R (R Z1733 u36 36) u38 38),Z6875,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2684,Z3550⟩,⟨⟨Z1008,(R Z5188 u56 56),Z1008,Z1008⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7433,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2887,Z3784⟩⟩,⟨⟨⟨Z177,(R Z4175 u56 56),Z177,Z177⟩,⟨(R u27 Z1399 27),(R Z6462 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z7686,Z2382,Z2382⟩,Z3174⟩,⟨⟨Z560,(R Z4556 u36 36),Z560,Z560⟩,⟨(R u27 Z1564 27),(R Z6785 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2570,Z7782,Z2570,Z2570⟩,Z3302⟩,⟨⟨Z777,(R (R Z4859 u8 8) u36 36),Z777,Z777⟩,⟨Z1815,Z7333,Z1815,Z1815⟩,(R u101 Z2729 101),Z3602⟩,⟨⟨Z1110,Z5601,Z1110,Z1110⟩,⟨(R u74 Z2152 74),Z7452,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2935 121),Z3830⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4268,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1450,Z6524,Z1450,Z1450⟩,⟨Z2421,(R Z7706 u104 104),Z2421,Z2421⟩,Z3200⟩,⟨⟨Z644,Z4621,Z644,Z644⟩,⟨Z1606,Z6829,Z1606,Z1606⟩,⟨Z2594,(R Z7808 u104 104),Z2594,Z2594⟩,Z3339⟩,⟨⟨Z812,(R Z4917 u56 56),Z812,Z812⟩,⟨(R (R u37 Z1888 37) u38 38),Z7352,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R (R Z2779 u38 38) u56 56),Z3645⟩,⟨⟨Z1203,(R Z5847 u56 56),Z1203,Z1203⟩,⟨(R u44 Z2224 44),Z7476,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2955 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4023 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6233,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2311 101),Z7646,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3052⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4384 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1515,Z6591,Z1515,Z1515⟩,⟨(R u44 Z2448 44),(R Z7733 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3258⟩,⟨⟨(R u74 Z704 74),Z4700,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1657,Z6853,Z1657,Z1657⟩,(R (R Z2670 u36 36) u56 56),Z3473⟩,⟨⟨Z936,Z5139,Z936,Z936⟩,⟨(R u37 Z1960 37),Z7389,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2839,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z1383 91),Z6328,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2359,(R Z7666 u104 104),Z2359,Z2359⟩,(R u121 Z3142 121)⟩,⟨⟨Z512,Z4508,Z512,Z512⟩,⟨Z1539,Z6768,Z1539,Z1539⟩,⟨(R u57 Z2490 57),Z7759,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3286 u56 56)⟩,⟨⟨Z747,(R (R (R Z4809 u8 8) u56 56) u86 86),Z747,Z747⟩,⟨Z1752,Z6881,Z1752,Z1752⟩,Z2688,Z3568⟩,⟨⟨(R u82 Z1019 82),(R Z5399 u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7438,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z2898,Z3792⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4184,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u27 Z1404 27),Z6476,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,Z7692,Z2392,Z2392⟩,Z3180⟩,⟨⟨Z582,(R Z4568 u36 36),Z582,Z582⟩,⟨(R u27 Z1571 27),Z6791,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u82 Z2577 82),Z7786,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3306⟩,⟨⟨Z793,(R Z4883 u8 8),Z793,Z793⟩,⟨Z1854,Z7338,Z1854,Z1854⟩,(R u101 Z2738 101),Z3615⟩,⟨⟨(R (R Z1174 u7 7) u21 21),Z5691,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u74 Z2163 74),Z7457,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2940 121),Z3854⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z4288,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u85 Z1475 85),Z6535,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2431,(R Z7710 u104 104),Z2431,Z2431⟩,Z3204⟩,⟨⟨Z660,Z4640,Z660,Z660⟩,⟨Z1620,Z6834,Z1620,Z1620⟩,⟨Z2616,(R Z7812 u104 104),Z2616,Z2616⟩,Z3353⟩,⟨⟨Z817,(R Z4981 u36 36),Z817,Z817⟩,⟨(R u101 Z1892 101),Z7357,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2801 u86 86),Z3663⟩,⟨⟨(R (R Z1225 u8 8) u56 56),Z5968,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2230 44),Z7483,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2975 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4036 u8 8) u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1331 u10 10) u18 18),Z6246,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u101 Z2320 101),Z7650,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3100⟩,⟨⟨(R u74 Z491 74),Z4428,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1520,Z6598,Z1520,Z1520⟩,⟨(R u44 Z2452 44),Z7738,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3263⟩,⟨⟨(R u74 Z710 74),(R Z4716 u56 56),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6858 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2675,Z3510⟩,⟨⟨(R u91 Z967 91),(R Z5144 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1972 37),Z7423,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2850,Z3752⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4128,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1388 91),Z6343,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2369,Z7676,Z2369,Z2369⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z531 27),Z4524,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1548 u86 86),Z6774,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2541,Z7763,Z2541,Z2541⟩,Z3293⟩,⟨⟨(R u71 Z758 71),(R Z4830 u8 8),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R Z1763 u66 66),Z7298,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2692,Z3575⟩,⟨⟨(R u82 Z1030 82),(R Z5457 u86 86),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u121 Z2106 121),Z7443,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2910 u104 104),Z3813⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4216 u36 36),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u91 Z1424 91),Z6496,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2403,Z7696,Z2403,Z2403⟩,Z3187⟩,⟨⟨(R u74 Z602 74),(R Z4584 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1585 91),Z6820,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2581,Z7794,Z2581,Z2581⟩,Z3310⟩,⟨⟨(R Z801 u8 8),(R (R Z4894 u8 8) u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1867 u104 104),Z7342,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u101 (R u85 Z2746 85) 101),Z3632⟩,⟨⟨(R u85 (R u71 Z1186 71) 85),(R Z5747 u56 56),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u44 Z2175 44),(R Z7462 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2947 57),Z3861⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z4308,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1496,Z6546,Z1496,Z1496⟩,⟨Z2435,Z7720,Z2435,Z2435⟩,Z3208⟩,⟨⟨Z671,(R Z4657 u56 56),Z671,Z671⟩,⟨Z1626,Z6838,Z1626,Z1626⟩,⟨Z2626,Z7834,Z2626,Z2626⟩,Z3441⟩,⟨⟨Z821,Z4988,Z821,Z821⟩,⟨(R u101 Z1898 101),Z7364,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2805 u86 86),Z3689⟩,⟨⟨Z1234,Z5983,Z1234,Z1234⟩,⟨(R u44 Z2239 44),Z7488,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2979 121),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u74 Z1352 74),Z6310,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2345,Z7655,Z2345,Z2345⟩,Z3105⟩,⟨⟨(R u74 Z498 74),Z4460,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1526,(R Z6610 u104 104),Z1526,Z1526⟩,⟨Z2465,(R Z7743 u104 104),Z2465,Z2465⟩,Z3268⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4732,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6869,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2679,Z3545⟩,⟨⟨(R Z985 u81 81),(R (R Z5153 u36 36) u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z1998 101),Z7428,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2856,Z3763⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4156,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1395 27),Z6454,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2377,Z7681,Z2377,Z2377⟩,Z3166⟩,⟨⟨(R u91 Z550 91),(R Z4540 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1554 27),Z6781,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2563 u18 18),(R Z7771 u104 104),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3298⟩,⟨⟨(R u71 Z765 71),(R Z4837 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R Z1787 u36 36),Z7303,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2698,Z3593⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R Z5499 u56 56) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R u44 Z2128 44),Z7448,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2930 121),Z3820⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),(R Z4240 u56 56),(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨(R u91 Z1428 91),Z6520,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2412,Z7701,Z2412,Z2412⟩,Z3195⟩,⟨⟨Z621,Z4604,Z621,Z621⟩,⟨(R u91 Z1592 91),Z6825,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2585 82),(R Z7804 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3314⟩,⟨⟨Z808,(R (R Z4900 u8 8) u56 56),Z808,Z808⟩,⟨(R u37 Z1879 37),Z7348,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2771,Z3639⟩,⟨⟨(R u71 Z1193 71),(R (R Z5770 u36 36) u56 56),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2219 u108 108),(R Z7466 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2951 57),Z3868⟩⟩,⟨⟨⟨(R u71 Z384 71),(R (R Z4332 u36 36) u86 86),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1504,Z6557,Z1504,Z1504⟩,⟨(R u44 Z2440 44),Z7724,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3219⟩,⟨⟨Z687,Z4668,Z687,Z687⟩,⟨Z1640,Z6843,Z1640,Z1640⟩,⟨Z2644,Z7838,Z2644,Z2644⟩,Z3456⟩,⟨⟨Z827,Z5010,Z827,Z827⟩,⟨(R u101 Z1936 101),Z7369,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2827 u56 56),Z3694⟩,⟨⟨Z1245,Z5991,Z1245,Z1245⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7637,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 (R u27 Z3003 27) 57),(R Z3988 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4008 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6016,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),Z7642,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z406,(R Z4364 u86 86),Z406,Z406⟩,⟨Z1510,Z6580,Z1510,Z1510⟩,⟨Z2445,Z7729,Z2445,Z2445⟩,Z3245⟩,⟨⟨Z701,Z4688,Z701,Z701⟩,⟨Z1654,(R Z6848 u104 104),Z1654,Z1654⟩,Z2651,Z3470⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z5095 u86 86),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z7376 u104 104),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,Z2834,Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1380 91),(R Z6318 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),(R Z7662 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4488,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1533,(R Z6628 u104 104),Z1533,Z1533⟩,⟨(R Z2485 u104 104),Z7755,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3277⟩,⟨⟨Z727,(R Z4788 u8 8),Z727,Z727⟩,⟨(R (R Z1734 u36 36) u38 38),Z6876,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2685,Z3563⟩,⟨⟨(R Z1011 u18 18),(R Z5237 u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7434,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z2889,Z3786⟩⟩,⟨⟨⟨Z185,(R Z4176 u56 56),Z185,Z185⟩,⟨(R u27 Z1400 27),(R Z6464 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2385,Z7688,Z2385,Z2385⟩,Z3175⟩,⟨⟨Z565,(R Z4560 u36 36),Z565,Z565⟩,⟨(R u27 Z1565 27),Z6787,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2571 82),Z7783,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3303⟩,⟨⟨Z778,(R (R Z4861 u8 8) u36 36),Z778,Z778⟩,⟨Z1817,Z7334,Z1817,Z1817⟩,(R u101 Z2732 101),Z3603⟩,⟨⟨Z1148,(R Z5608 u36 36),Z1148,Z1148⟩,⟨Z2160,(R Z7453 u104 104),Z2160,Z2160⟩,(R u121 Z2936 121),Z3833⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4272,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1457,Z6530,Z1457,Z1457⟩,⟨Z2427,(R Z7707 u104 104),Z2427,Z2427⟩,Z3201⟩,⟨⟨Z647,Z4624,Z647,Z647⟩,⟨Z1608,Z6830,Z1608,Z1608⟩,⟨Z2600,(R Z7809 u104 104),Z2600,Z2600⟩,Z3341⟩,⟨⟨Z813,Z4924,Z813,Z813⟩,⟨(R u101 Z1889 101),Z7353,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2790,Z3647⟩,⟨⟨Z1206,(R Z5848 u56 56),Z1206,Z1206⟩,⟨(R u44 Z2226 44),Z7477,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2956 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4024 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6234,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),Z7647,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4396,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1516,Z6592,Z1516,Z1516⟩,⟨Z2449,Z7735,Z2449,Z2449⟩,Z3259⟩,⟨⟨(R u70 Z705 70),Z4704,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1658,Z6854,Z1658,Z1658⟩,(R (R Z2672 u36 36) u56 56),Z3475⟩,⟨⟨(R u27 Z941 27),Z5140,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1961 37),Z7392,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2840,Z3747⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4108 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1384 91),Z6332,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2365,Z7673,Z2365,Z2365⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z518 27),Z4512,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1542,Z6769,Z1542,Z1542⟩,⟨(R u57 Z2499 57),Z7760,(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z749 u7 7),(R Z4827 u8 8),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1759,Z7295,Z1759,Z1759⟩,Z2689,Z3570⟩,⟨⟨(R u82 Z1027 82),(R Z5436 u86 86),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u57 Z2067 57),Z7439,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2903,Z3799⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4188,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u91 Z1421 91),Z6480,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2394,Z7693,Z2394,Z2394⟩,Z3181⟩,⟨⟨(R u44 Z583 44),(R Z4572 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1572 27),Z6792,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2578,Z7788,Z2578,Z2578⟩,Z3307⟩,⟨⟨Z796,(R (R Z4885 u8 8) u56 56),Z796,Z796⟩,⟨Z1860,Z7339,Z1860,Z1860⟩,(R u101 Z2740 101),Z3616⟩,⟨⟨(R u85 (R u71 Z1177 71) 85),(R (R Z5713 u36 36) u56 56),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R Z2164 u108 108),Z7458,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2941 121),Z3858⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),Z4296,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u85 Z1481 85),Z6536,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2432,(R Z7711 u104 104),Z2432,Z2432⟩,Z3205⟩,⟨⟨(R Z666 u69 69),Z4644,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1621,Z6835,Z1621,Z1621⟩,⟨Z2618,(R Z7814 u104 104),Z2618,Z2618⟩,Z3355⟩,⟨⟨Z818,Z4982,Z818,Z818⟩,⟨(R u101 Z1894 101),Z7359,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2802 u86 86),Z3665⟩,⟨⟨(R (R Z1226 u8 8) u56 56),Z5972,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 Z2233 44),Z7484,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2976 121),Z3888⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R Z4040 u8 8),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u82 Z1344 82),Z6256,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u101 Z2322 101),Z7651,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u74 Z492 74),(R Z4432 u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1522,Z6599,Z1522,Z1522⟩,⟨(R u44 Z2453 44),Z7739,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3264⟩,⟨⟨(R u70 Z711 70),(R Z4720 u56 56),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6859 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2676,Z3512⟩,⟨⟨(R u91 Z971 91),Z5145,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1995 101),Z7424,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2853,Z3753⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4140,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1389 91),Z6450,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z7677,Z2371,Z2371⟩,Z3155⟩,⟨⟨(R u91 Z544 91),Z4528,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1549,Z6775,Z1549,Z1549⟩,⟨Z2547,Z7766,Z2547,Z2547⟩,Z3294⟩,⟨⟨(R u71 Z759 71),(R (R Z4834 u8 8) u56 56),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1765,(R Z7299 u104 104),Z1765,Z1765⟩,Z2693,Z3577⟩,⟨⟨(R u82 Z1031 82),(R (R Z5460 u56 56) u86 86),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u121 Z2109 121),Z7444,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2911 u104 104),Z3814⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4224,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1425 91),Z6500,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2404,(R Z7697 u104 104),Z2404,Z2404⟩,Z3192⟩,⟨⟨(R u74 Z605 74),(R Z4588 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1586 91),(R Z6821 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u82 Z2582 82),Z7795,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3311⟩,⟨⟨(R Z802 u8 8),(R Z4895 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1869 u104 104) u108 108),Z7343,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2753,Z3633⟩,⟨⟨(R u85 (R u71 Z1188 71) 85),(R Z5748 u56 56),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u44 Z2179 44),(R Z7463 u104 104),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 Z2948 57),Z3862⟩⟩,⟨⟨⟨(R u71 (R u70 Z380 70) 71),Z4312,(R u71 (R u70 Z380 70) 71),(R u71 (R u70 Z380 70) 71)⟩,⟨Z1500,Z6548,Z1500,Z1500⟩,⟨(R u44 Z2436 44),Z7721,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3209⟩,⟨⟨Z674,(R Z4659 u56 56),Z674,Z674⟩,⟨Z1627,Z6839,Z1627,Z1627⟩,⟨Z2630,Z7835,Z2630,Z2630⟩,Z3443⟩,⟨⟨Z822,Z4990,Z822,Z822⟩,⟨(R u101 Z1899 101),Z7365,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2806,Z3690⟩,⟨⟨Z1235,Z5984,Z1235,Z1235⟩,⟨(R u44 Z2242 44),Z7633,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2980 121),(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z6311,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2348,Z7657,Z2348,Z2348⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z501 74),Z4464,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1527,(R Z6612 u104 104),Z1527,Z1527⟩,⟨Z2471,(R Z7745 u104 104),Z2471,Z2471⟩,Z3270⟩,⟨⟨(R u74 Z716 74),(R Z4738 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6870,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2680,Z3546⟩,⟨⟨Z989,(R Z5168 u56 56),Z989,Z989⟩,⟨(R u101 (R u71 Z1999 71) 101),Z7429,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2857,Z3775⟩⟩,⟨⟨⟨Z172,Z4160,Z172,Z172⟩,⟨(R u27 Z1396 27),Z6455,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2379,Z7682,Z2379,Z2379⟩,Z3167⟩,⟨⟨(R u91 Z554 91),Z4544,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1558 27),Z6782,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2564 u18 18),(R Z7773 u104 104),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3299⟩,⟨⟨(R u71 Z768 71),(R (R Z4839 u8 8) u36 36),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R Z1788 u36 36),Z7304,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2700,Z3595⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R Z5504 u56 56) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u44 Z2129 44),Z7449,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2931 121),Z3822⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86),Z4244,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86)⟩,⟨(R u91 Z1429 91),Z6521,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,Z7702,Z2414,Z2414⟩,Z3196⟩,⟨⟨Z640,(R Z4608 u56 56),Z640,Z640⟩,⟨(R u91 Z1596 91),Z6826,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2586 82),(R Z7805 u104 104),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3315⟩,⟨⟨Z809,(R Z4903 u8 8),Z809,Z809⟩,⟨(R u37 Z1880 37),Z7349,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R Z2774 u38 38) u56 56),Z3641⟩,⟨⟨(R u71 Z1194 71),(R Z5819 u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2220 u108 108),(R Z7467 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2952 57),Z3874⟩⟩,⟨⟨⟨(R u71 Z385 71),(R Z4344 u86 86),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1505,Z6558,Z1505,Z1505⟩,⟨(R u44 Z2441 44),Z7725,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3233⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4672,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨Z1642,Z6844,Z1642,Z1642⟩,⟨Z2645,Z7840,Z2645,Z2645⟩,Z3460⟩,⟨⟨Z828,(R Z5014 u36 36),Z828,Z828⟩,⟨(R u101 Z1937 101),(R Z7371 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2829 u56 56),Z3696⟩,⟨⟨Z1246,Z5995,Z1246,Z1246⟩,⟨Z2276,Z7638,Z2276,Z2276⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z3991 u8 8) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24567 ok24567)
