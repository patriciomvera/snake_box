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
private def s32591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195197) (lf 8560280156475442823248) (lf 57349)) (node (lf 99517413499013) (lf 1144001176435408926) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 9150593959243499175976) (lf 581699) (lf 581699)) (node (lf 128108608659657) (lf 140746616209416) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723173) (lf 1135032460087623780) (lf 59927477723173) (lf 59927477723173)) (node (lf 184724396580942) (lf 1008916280579457088) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859763) (lf 8707754992490189996044) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 878300893987373086) (lf 1237015) (lf 1237015)) (node (lf 1564839) (lf 9298167903037351002136) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 936847138179645452) (lf 14832853147) (lf 14832853147)) (node (lf 141304224768189) (lf 936833390257504282) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10551960982613777367054) (lf 1116999922857476160) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115557187765) (lf 9371909845535072895004) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838161) (lf 17181335680) (lf 8657838161) (lf 8657838161)) (node (lf 3547567) (lf 13288128560) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 1026915282704957484) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614601) (lf 963880282963492908) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742819) (lf 5682236762817187397644) (lf 7315742819) (lf 7315742819))) (node (node (lf 95118293082253) (lf 3277185) (lf 95118293082253) (lf 95118293082253)) (node (lf 34637904994319) (lf 9297861658262689251352) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 1144031966519083094) (lf 14698602707) (lf 14698602707)) (node (lf 16980549845) (lf 7305604285601620901902) (lf 16980549845) (lf 16980549845))) (node (node (lf 204809) (lf 1026927928699289640) (lf 204809) (lf 204809)) (node (lf 8120639529) (lf 8264898035527627112476) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441811996) (lf 12013748250) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9335178535360133824700) (lf 8191246166121964421146) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671562897) (lf 1135023667417153620) (lf 10671562897) (lf 10671562897)) (node (lf 139100905971885) (lf 7896017198347805163550) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007331) (lf 1062963869255565392) (lf 15504007331) (lf 15504007331)) (node (lf 3244303) (lf 114361826410556) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3342685) (lf 2617319431) (lf 2617319431)) (node (lf 89462576903014139050622984) (lf 1026922979286351930) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1794253) (lf 1144024268192858158) (lf 1794253) (lf 1794253)) (node (lf 1892527) (lf 9445426597056309575692) (lf 1892527) (lf 1892527))) (node (node (lf 927828394321764486) (lf 126456924602470) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1369129474381414440) (lf 6862972505321892069400) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5839151175) (lf 9298167936022699835476) (lf 5839151175) (lf 5839151175)) (node (lf 8658034793) (lf 7305757407988951777294) (lf 8658034793) (lf 8658034793))) (node (node (lf 837756402579759250) (lf 109964250431534) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819341499) (lf 6862999529118679597084) (lf 12819341499) (lf 12819341499)) (node (lf 69825498701911) (lf 1466416) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808609) (lf 846766893926055972) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 864778000343957648) (lf 1117019164512288870) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 8523341883) (lf 9298194927933650157598) (lf 8523341883) (lf 8523341883)) (node (lf 1099008067021611234) (lf 6936615357632695353352) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3490079) (lf 129755660517446) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061028098481635332) (lf 3309929) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745468579) (lf 963886878154211412) (lf 11745468579) (lf 11745468579)) (node (lf 5302181903) (lf 8265096207105371308084) (lf 5302181903) (lf 5302181903)) (node (lf 140753327947984) (lf 1044912086343614476) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 221203) (lf 1135014318682636312) (lf 221203) (lf 221203)) (node (lf 846777897163571364) (lf 9297996766251510611992) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510272537) (lf 12013600776) (lf 6510272537) (lf 6510272537)) (node (lf 17114816731) (lf 8191291195521168441358) (lf 17114816731) (lf 17114816731))) (node (node (lf 10478164998020038606860) (lf 1144021519816441908) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 33539064438813) (lf 7822284264148849655836) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194702) (lf 13289021510) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17249067233) (lf 129753378816036) (lf 17249067233) (lf 17249067233))) (node (node (lf 55528357437477) (lf 837755302262030364) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862583857) (lf 9371810772940340330536) (lf 70922862583857) (lf 70922862583857)) (node (lf 15638257831) (lf 8191093033839028895752) (lf 15638257831) (lf 15638257831)) (node (lf 3326257) (lf 140753327095916) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 8707863116264642429008) (lf 286727)) (node (lf 6641602578041397330052) (lf 864783497096069160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1859779) (lf 9298275998224501112872) (lf 1859779) (lf 1859779)) (node (lf 136904835915977) (lf 8560181037701221892104) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454317793297612932) (lf 3539321) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611185293) (lf 1144052853481914492) (lf 11611185293) (lf 11611185293)) (node (lf 15101206733) (lf 1144024269400817728) (lf 15101206733) (lf 15101206733)) (node (lf 8121131109) (lf 8560226075896518934540) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893331) (lf 1116999920575774750) (lf 10268893331) (lf 10268893331)) (node (lf 2023591) (lf 6641539521041959993372) (lf 2023591) (lf 2023591)) (node (lf 14698569883) (lf 1044933529236733964) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719069) (lf 103364428267546) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14966579355) (lf 117661167542358) (lf 14966579355) (lf 14966579355)) (node (lf 103916399665325) (lf 9298167905236374257692) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490641) (lf 990900781685899334) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227913) (lf 15570108464) (lf 3227913) (lf 3227913)))) (node (node (node (lf 73733) (lf 3244369) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 109962840899630) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362699792520) (lf 9298167914032467279916) (lf 114362699792520) (lf 114362699792520)) (node (lf 68726792429613) (lf 7674485122781442850828) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 774704907479523460) (lf 107212853870620) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433767) (lf 6862900447727854010392) (lf 1433767) (lf 1433767)) (node (lf 1744981) (lf 1035953272043389028) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 6936714440123032567822) (lf 16443416757) (lf 16443416757))) (node (node (lf 32437673631771) (lf 1144021519011135528) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 9297915703657241051164) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928845) (lf 999897533902471194) (lf 123709890928845) (lf 123709890928845)) (node (lf 115457138711704186634616894) (lf 8117504225823265783834) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15100797073) (lf 1035945575126450262) (lf 15100797073) (lf 15100797073)) (node (lf 9298023808194401697964) (lf 9297969747952281223198) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 64328745951333) (lf 1044957171353976926) (lf 64328745951333) (lf 64328745951333)) (node (lf 3227925) (lf 129754989428796) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 1008911879311720512) (lf 92919941079177) (lf 92919941079177)) (node (lf 119860593524930) (lf 7084387492795500675124) (lf 119860593524930) (lf 119860593524930)) (node (lf 17114652847) (lf 7305649320498383061004) (lf 17114652847) (lf 17114652847))) (node (node (lf 79724190736521) (lf 878287699444989976) (lf 79724190736521) (lf 79724190736521)) (node (lf 417811) (lf 7896017195049270280216) (lf 417811) (lf 417811)) (node (lf 122609976631495) (lf 9150612004428334268512) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956283577) (lf 120955809267726) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 981886983952621714) (lf 1116999921649516590) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845873339) (lf 8264952078723155656732) (lf 16845873339) (lf 16845873339)) (node (lf 105784551419033653416149022) (lf 120952453488688) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590849) (lf 990882084149395492) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1008911880251703440) (lf 1144050657881211000) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12953575611) (lf 6641611585233067819048) (lf 12953575611) (lf 12953575611)) (node (lf 1099008066820260004) (lf 8190993954647226564616) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227941) (lf 127557308317776) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188972293469052932) (lf 3244397) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11678351522) (lf 1135023663994601556) (lf 11678351522) (lf 11678351522)) (node (lf 1712335) (lf 9298023806540972556346) (lf 1712335) (lf 1712335)) (node (lf 2023669) (lf 8707709956493916209164) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 878296495806578716) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574692) (lf 1117002668952191000) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120868889) (lf 936847137911209992) (lf 8120868889) (lf 8120868889)) (node (lf 2072701) (lf 9445723835731228196878) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 1008913531397734458) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 1035937875927810076) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918370892693662) (lf 13959618640) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224751809) (lf 8560181053094384680996) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88255274414894044227608610) (lf 963856091828633628) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268288241712) (lf 1026930677478359080) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076843046387410583718) (lf 990866690986606600) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522869) (lf 9445669823322025230406) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 9445732885811436437596) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1035920282936459304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 8264952087519248678956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241449) (lf 8191291192222633558024) (lf 15638241449) (lf 15638241449))) (node (node (lf 122891) (lf 3391869) (lf 122891) (lf 122891)) (node (lf 15906218125) (lf 6641530511643681980440) (lf 15906218125) (lf 15906218125)) (node (lf 14027399313) (lf 9371954901322555981888) (lf 14027399313) (lf 14027399313)) (node (lf 8389566517) (lf 8707854071681992327180) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546515) (lf 878297596123529256) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 8412426952121298173980) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057749) (lf 9529876494) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 108861986488346) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14966579343) (lf 136352865214584) (lf 14966579343) (lf 14966579343)) (node (lf 139100906021037) (lf 9150620974244193681436) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305041) (lf 1112516664597741638) (lf 15101305041) (lf 15101305041)) (node (lf 3178765) (lf 1044943972181000240) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3162451) (lf 303109) (lf 303109)) (node (lf 31339370061861) (lf 864790094165835828) (lf 31339370061861) (lf 31339370061861)) (node (lf 127557309112456) (lf 6862999539014284247086) (lf 127557309112456) (lf 127557309112456)) (node (lf 16980484325) (lf 693631311650439180) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828892453707908) (lf 107214061830190) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226767) (lf 8486213926217247342616) (lf 12819226767) (lf 12819226767)) (node (lf 761941) (lf 1117019164847833190) (lf 761941) (lf 761941)) (node (lf 974951) (lf 8191093037137563779086) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897410068490) (lf 1008913530458210348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 7822194192156302082076) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 846775147242684452) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249067199) (lf 9445669799132769419290) (lf 17249067199) (lf 17249067199))) (node (node (lf 15100780697) (lf 1035951072684589152) (lf 15100780697) (lf 15100780697)) (node (lf 9298023808193998979228) (lf 1117002669354844190) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134604255219359170596) (lf 5682227753418909384712) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3195163) (lf 8191246184813662093372) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13355786375) (lf 3539301) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160357) (lf 116561655496788) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738445) (lf 8486340042399976734772) (lf 14832738445) (lf 14832738445)) (node (lf 2105581) (lf 8707601870102859120652) (lf 2105581) (lf 2105581))) (node (node (lf 114908697059465) (lf 878307490654584856) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466515) (lf 9150395792063801491480) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 9150621013826612281444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 140747018862606) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6241361947) (lf 109964250480692) (lf 6241361947) (lf 6241361947)) (node (lf 1548349) (lf 9297969746852769595420) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 12616958003) (lf 140202833862871) (lf 140202833862871)) (node (lf 14167680482238421270592) (lf 7305757420083579682852) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 10699552943005363372067) (lf 109961364504600) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12819325103) (lf 8486313014205142695976) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 8191047997842755108872) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457321) (lf 127558113624156) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 1135024763506229334) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 1144024268998164538) (lf 13893165199) (lf 13893165199)) (node (lf 2007219) (lf 122055186694156) (lf 2007219) (lf 2007219))) (node (node (lf 5704491033) (lf 954870333855924252) (lf 5704491033) (lf 5704491033)) (node (lf 1515699) (lf 8412670144302153367576) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 1153019920025387016) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 90170288537626) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14832345229) (lf 1135014320964337722) (lf 14832345229) (lf 14832345229)) (node (lf 68723839311901) (lf 7896161312436369653788) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690051153) (lf 14898937907) (lf 53332690051153) (lf 53332690051153)) (node (lf 17249018081) (lf 8707800041680603316260) (lf 17249018081) (lf 17249018081))) (node (node (lf 99517145063587) (lf 1134992877669023772) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806492703664571351088) (lf 1144024267790204968) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 66527500754985) (lf 8117414143935113560072) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473719) (lf 9445723866517553774662) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 864785696119324716) (lf 6912598055) (lf 6912598055)) (node (lf 8486430125394151096454) (lf 8265006130714777223212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016041) (lf 8560280116893024223240) (lf 16712016041) (lf 16712016041))) (node (node (lf 1206988890263601156) (lf 3383707) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812884109) (lf 7895909108658213191704) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107603027) (lf 1144030867007455316) (lf 6107603027) (lf 6107603027)) (node (lf 16712114405) (lf 9445732841830971326476) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 109964250382376) (lf 14429642887) (lf 14429642887)) (node (lf 4362543145) (lf 6420223628153316507676) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861204) (lf 936847138313863182) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131228) (lf 127553684439066) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10671595673) (lf 1008922877850550356) (lf 10671595673) (lf 10671595673)) (node (lf 139101174472885) (lf 7822176178857304195102) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 1153030364848906310) (lf 6913040483) (lf 6913040483)) (node (lf 3293453) (lf 1044956066809086000) (lf 3293453) (lf 3293453)))) (node (node (node (lf 90169349832837) (lf 3195229) (lf 90169349832837) (lf 90169349832837)) (node (lf 57728185999397) (lf 864793392700719162) (lf 57728185999397) (lf 57728185999397)) (node (lf 876635) (lf 954873083842953262) (lf 876635) (lf 876635)) (node (lf 16980484269) (lf 7674539165976971395084) (lf 16980484269) (lf 16980484269))) (node (node (lf 9961593105863866925062) (lf 116561319952468) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416605737) (lf 6862945483724127797272) (lf 35737416605737) (lf 35737416605737)) (node (lf 16376307922) (lf 8265105231896812109908) (lf 16376307922) (lf 16376307922)) (node (lf 2023655) (lf 999877188910448654) (lf 2023655) (lf 2023655))) (node (node (lf 120409073885339) (lf 1135014320024813612) (lf 120409073885339) (lf 120409073885339)) (node (lf 9150449853405299277976) (lf 900815593455075356) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811278492) (lf 936847139790258212) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105473) (lf 9445723842328297963546) (lf 2105473) (lf 2105473))) (node (node (lf 12953264273) (lf 1035953271707844708) (lf 12953264273) (lf 12953264273)) (node (lf 4362592287) (lf 9298113863140357341214) (lf 4362592287) (lf 4362592287)) (node (lf 134706081112293) (lf 7305541231908302716936) (lf 134706081112293) (lf 134706081112293)) (node (lf 3375389) (lf 114362497499206) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3457383) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468516) (lf 126457260146790) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436465223) (lf 8265006135112823734324) (lf 5436465223) (lf 5436465223)) (node (lf 2105553) (lf 891789696731316236) (lf 2105553) (lf 2105553))) (node (node (lf 14026940557) (lf 1008913529116033048) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 8264979098121896673304) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272597) (lf 74770213634056) (lf 6510272597) (lf 6510272597)) (node (lf 8523833403) (lf 8560181040999756775438) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878285) (lf 1026927929504596020) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311931) (lf 8486340029205837201436) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612375) (lf 891816092325429308) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249067261) (lf 114360215797796) (lf 17249067261) (lf 17249067261))) (node (node (lf 1368227) (lf 756690508969213980) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 9150422822457658785832) (lf 17114325167) (lf 17114325167)) (node (lf 13208400238713586106406) (lf 90169080578056) (lf 13208400238713586106406) (lf 13208400238713586106406)) (node (lf 3178801) (lf 129757271130206) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110511187370117) (lf 3424627) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538393350157) (lf 1117015862554853472) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 8486511182484352008250) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 7674737324360576057356) (lf 2056419) (lf 2056419))) (node (node (lf 10182981046451145162756) (lf 1035935127148740636) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 2023609) (lf 9150548914451132366872) (lf 2023609) (lf 2023609)) (node (lf 6107586587) (lf 76969236889612) (lf 6107586587) (lf 6107586587)) (node (lf 68726792364093) (lf 8707601877799440515098) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1302559) (lf 963877535526600768) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 8265105201110486532124) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329681) (lf 15570722920) (lf 70925010329681) (lf 70925010329681)) (node (lf 3162371) (lf 8707863092075386617892) (lf 3162371) (lf 3162371))) (node (node (lf 99517413531813) (lf 1008893187614048286) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559293) (lf 8265105207707556298792) (lf 17248559293) (lf 17248559293)) (node (lf 1621361843598311464) (lf 120955406614536) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3391803) (lf 8707908146763358076998) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 8707854109065387671632) (lf 155653)) (node (lf 125906229502117) (lf 774711504548495400) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 9298167911833444024360) (lf 680003) (lf 680003)) (node (lf 16712016103) (lf 7674737322161552801800) (lf 16712016103) (lf 16712016103))) (node (node (lf 6198790635083801870468) (lf 3424633) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403915789) (lf 1135033559599251558) (lf 59926403915789) (lf 59926403915789)) (node (lf 184724396580942) (lf 1026930679088971840) (lf 184724396580942) (lf 184724396580942)) (node (lf 9224480056518695862450) (lf 9445624755439914237964) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2080579607) (lf 878307491057238046) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 8486529178191163850776) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 1112503466565697548) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180253) (lf 999883785980215322) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10671579287) (lf 1135014321366990912) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187757) (lf 8412724189696705167388) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025212113) (lf 17181892736) (lf 123710025212113) (lf 123710025212113)) (node (lf 3383707) (lf 13959299120) (lf 3383707) (lf 3383707)))) (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515811) (lf 1116987275252531244) (lf 15503515811) (lf 15503515811)) (node (lf 128106595147913) (lf 1008916279237279788) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255283307) (lf 639588116121894924) (lf 8255283307) (lf 8255283307))) (node (node (lf 112710479126669) (lf 3309953) (lf 112710479126669) (lf 112710479126669)) (node (lf 1360121175547961382) (lf 6198817661073102192664) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14430134419) (lf 1117015866312949856) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 7674539167076483022862) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893321) (lf 1035935127954047016) (lf 10268893321) (lf 10268893321)) (node (lf 8120639513) (lf 8412471988117571960860) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 16577151002) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872510601273245884) (lf 8560181047596826542106) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12953313433) (lf 1144030866671910996) (lf 12953313433) (lf 12953313433)) (node (lf 139100905971869) (lf 8264952079822667284510) (lf 139100905971869) (lf 139100905971869)) (node (lf 1035953273856082082) (lf 1153035865829670992) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293455) (lf 120958896275516) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4764803079) (lf 3162463) (lf 4764803079) (lf 4764803079)) (node (lf 89464347826477860678582308) (lf 1116994971833925690) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695939) (lf 8486511175887282241582) (lf 1695939) (lf 1695939)) (node (lf 2089167) (lf 738667307924226060) (lf 2089167) (lf 2089167))) (node (node (lf 927837190414786694) (lf 136352529252472) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 434227) (lf 9297942723055982067736) (lf 434227) (lf 434227)) (node (lf 6376054855) (lf 9298185950421209350228) (lf 6376054855) (lf 6376054855)) (node (lf 8121032761) (lf 8560136005003482988558) (lf 8121032761) (lf 8121032761))) (node (node (lf 981871590655615122) (lf 954870335063883822) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105016045559963) (lf 7084360458003596869660) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 2023472) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808577) (lf 11006246948) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1008893188419813520) (lf 1135033563021803622) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 4228243487) (lf 900814494748737576) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041039229092) (lf 78074452492296) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457315) (lf 140750776959046) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1188963496369373188) (lf 3342697) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12550791341) (lf 1008922874427998292) (lf 12550791341) (lf 12550791341)) (node (lf 6375989263) (lf 9298167918430513791028) (lf 6375989263) (lf 6375989263)) (node (lf 1007715) (lf 103363488743436) (lf 1007715) (lf 1007715))) (node (node (lf 679955) (lf 1144021517937393688) (lf 679955) (lf 679955)) (node (lf 9002857885867424759972) (lf 7822284261949826400280) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885273) (lf 9127780360) (lf 8120885273) (lf 8120885273)) (node (lf 17114816699) (lf 8560226076996030562318) (lf 17114816699) (lf 17114816699))) (node (node (lf 10537361549) (lf 878307492936286266) (lf 10537361549) (lf 10537361549)) (node (lf 68723570860077) (lf 7896071240443822080028) (lf 68723570860077) (lf 68723570860077)) (node (lf 8265145767599913156766) (lf 16577511494) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17249067201) (lf 140748495257636) (lf 17249067201) (lf 17249067201))) (node (node (lf 55528894308389) (lf 864776900026302492) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222010417) (lf 954873083440300072) (lf 35738222010417) (lf 35738222010417)) (node (lf 15504007367) (lf 8707601867903835865096) (lf 15504007367) (lf 15504007367)) (node (lf 3391797) (lf 8117504250012521594950) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 9445732879214366670928) (lf 286739)) (node (lf 8412526040113757855906) (lf 109962438246440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 9372080988917983051816) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 8707754990291166740488) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454317793767399558) (lf 3187075) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15906218149) (lf 5829873772398985314328) (lf 15906218149) (lf 15906218149)) (node (lf 14027432081) (lf 9298113881832055013440) (lf 14027432081) (lf 14027432081)) (node (lf 8121131061) (lf 8707800028486463782924) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671562903) (lf 1135014319085289502) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 6862900449926877265948) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 1062947927746248716) (lf 16846119067) (lf 16846119067)) (node (lf 141304224719037) (lf 7305757414586021543962) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10671546511) (lf 123158725681248) (lf 10671546511) (lf 10671546511)) (node (lf 103916399665309) (lf 9371954881531346681884) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101321425) (lf 1112510067527876678) (lf 15101321425) (lf 15101321425)) (node (lf 3260681) (lf 15838576688) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3260753) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 1008901983707070510) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747592) (lf 9298276000423524368428) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1639370194860933164) (lf 8559928838321111941132) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 918820095555379332) (lf 107212988088350) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564847) (lf 7822131139562495524888) (lf 1564847) (lf 1564847)) (node (lf 6241820755) (lf 1117018065336205412) (lf 6241820755) (lf 6241820755)) (node (lf 9298276040562678857908) (lf 90169483231246) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85232590831888008332066826) (lf 878300894926897196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 6641602571436743295004) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 1112511164086730778) (lf 139103322218709) (lf 139103322218709)) (node (lf 14093889002893308837950) (lf 8191291202118238208026) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 15101075615) (lf 1117010368419266646) (lf 15101075615) (lf 15101075615)) (node (lf 9298023808194401697948) (lf 9298023791147809767454) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930430971941) (lf 1153057309192093790) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277077) (lf 140750105870396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3375461) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 1116998270368809024) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832771277) (lf 900822192135553076) (lf 14832771277) (lf 14832771277)) (node (lf 17114456239) (lf 7674584201973245181964) (lf 17114456239) (lf 17114456239))) (node (node (lf 9731956877) (lf 878294296514854936) (lf 9731956877) (lf 9731956877)) (node (lf 1482931) (lf 8264952076524132401176) (lf 1482931) (lf 1482931)) (node (lf 122609976631447) (lf 9298276029010826690656) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153058410315284712) (lf 122055320911886) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1286173) (lf 1135014320159031342) (lf 1286173) (lf 1286173)) (node (lf 12819325083) (lf 8412526031313100505116) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424664121374) (lf 120958292295728) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889394241) (lf 999889283538354212) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1008911880117485712) (lf 1144052856904466556) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 12953575599) (lf 8264925063722461151272) (lf 12953575599) (lf 12953575599)) (node (lf 1099008067021611172) (lf 6051225685288554807304) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3260709) (lf 129756331606096) (lf 3260709) (lf 3260709)))) (node (node (node (lf 84122371432583) (lf 3260781) (lf 84122371432583) (lf 84122371432583)) (node (lf 12483674284) (lf 1144030863249358932) (lf 12483674284) (lf 12483674284)) (node (lf 14027448463) (lf 963880283903017018) (lf 14027448463) (lf 14027448463)) (node (lf 2056437) (lf 108861046964236) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 878300893853155356) (lf 14161240211) (lf 14161240211)) (node (lf 516153) (lf 1144024266716463128) (lf 516153) (lf 516153)) (node (lf 8120967193) (lf 1044933528968298504) (lf 8120967193) (lf 8120967193)) (node (lf 70926889607277) (lf 9445732842930482954254) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 121506572230797) (lf 1026927929907249210) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311925) (lf 1117002669220626460) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371950412022486253726) (lf 16577593424) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17249050849) (lf 8707755005684329529380) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274378863047984037892) (lf 1008892088102420508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806492703664705601592) (lf 1035937876733116456) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 999873890375565320) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 8191345269503022563398) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1116985076229275688) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023060679) (lf 9297969755648862617644) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 8560226073697495678984) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 6862891440528599253016) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206673) (lf 1008922878186094676) (lf 15101206673) (lf 15101206673)) (node (lf 7852564565) (lf 9445723834631716569100) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429642899) (lf 878300894658461736) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 9150296715071022415900) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767837) (lf 12013649934) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 114359544709146) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14966841503) (lf 138551888470140) (lf 14966841503) (lf 14966841503)) (node (lf 139100906021021) (lf 9298194926834138529820) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821469) (lf 1062958375723958342) (lf 17248821469) (lf 17248821469)) (node (lf 3195149) (lf 999913472794427440) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3195219) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 109963243552820) (lf 26940786647049) (lf 26940786647049)) (node (lf 745551) (lf 8486313017503677579310) (lf 745551) (lf 745551)) (node (lf 15906676941) (lf 6936669403027247153164) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 107214464483380) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 9150296712871999160344) (lf 26941189365801) (lf 26941189365801)) (node (lf 134155184283858) (lf 1144040762612105318) (lf 134155184283858) (lf 134155184283858)) (node (lf 974935) (lf 846754799298150414) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 1026927928967725100) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 9297933718055750565916) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 12013830180) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816735) (lf 8191345245313766752282) (lf 17114816735) (lf 17114816735))) (node (node (lf 12953297041) (lf 1117015865977405536) (lf 12953297041) (lf 12953297041)) (node (lf 1564735) (lf 1135017067864358942) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426148) (lf 6051162634893771505672) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244315) (lf 8560181066288524214332) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10134610055) (lf 3359079) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 117661167124566) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480269) (lf 9150422829054728552500) (lf 15906480269) (lf 15906480269)) (node (lf 1941713) (lf 9445471633052583362572) (lf 1941713) (lf 1941713))) (node (node (lf 14026940559) (lf 109964250251288) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 9297969744653746339864) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 806221308240166920) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315186360) (lf 7674737325460087685134) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537051025421) (lf 954870335466537012) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026805) (lf 900822190524940316) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025162911) (lf 12617932860) (lf 123710025162911) (lf 123710025162911)) (node (lf 14167680482238152835136) (lf 8117414159328276348964) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 11208532131) (lf 1116976280136253464) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 9150395800859894513704) (lf 12819325087) (lf 12819325087)) (node (lf 13208400238713586335814) (lf 8707556831907562078216) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3522857) (lf 129757136912476) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92918464454789) (lf 3482023) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538393350181) (lf 1144031962760986710) (lf 33538393350181) (lf 33538393350181)) (node (lf 1827023) (lf 8412670162993851039802) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 127552744914956) (lf 2056439) (lf 2056439))) (node (node (lf 5704687641) (lf 963877533110681628) (lf 5704687641) (lf 5704687641)) (node (lf 1564857) (lf 9150539907251877609496) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 806222408020246540) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492573) (lf 7305649328194964455450) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14832607389) (lf 1144021520219095098) (lf 14832607389) (lf 14832607389)) (node (lf 33538661785629) (lf 8265096193911231774748) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329693) (lf 14899634270) (lf 70925010329693) (lf 70925010329693)) (node (lf 17249018049) (lf 8191345250811324891172) (lf 17249018049) (lf 17249018049))) (node (node (lf 125905424130211) (lf 1144000076923781148) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575613) (lf 7896161319033439420456) (lf 12953575613) (lf 12953575613)) (node (lf 66527500738601) (lf 8560136001704948105224) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506487) (lf 8560289158177139441734) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 11342766243) (lf 109962706681900) (lf 11342766243) (lf 11342766243)) (node (lf 8486466154191170060422) (lf 9150449846254446313516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638012073) (lf 9445723832432693313544) (lf 15638012073) (lf 15638012073))) (node (node (lf 1206988891270258698) (lf 3408255) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1062952877763625100) (lf 8264843990133075312664) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102157552558725185994768402) (lf 1008923977697722454) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114389) (lf 9445777877827245113356) (lf 16712114389) (lf 16712114389))) (node (node (lf 7895918115861830975622) (lf 954870334661230632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 6641584557038233780252) (lf 4362543129) (lf 4362543129)) (node (lf 12839366271999406669852) (lf 1112503466699915278) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131196) (lf 129752707727386) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10671595665) (lf 1026937276360065108) (lf 10671595665) (lf 10671595665)) (node (lf 106115557073053) (lf 8264898036627138740254) (lf 106115557073053) (lf 106115557073053)) (node (lf 7181492323) (lf 1044949474772582480) (lf 7181492323) (lf 7181492323)) (node (lf 3326221) (lf 1062970465587003440) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3244381) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 109963646206010) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519692063621130) (lf 963880283097710638) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 15906480301) (lf 8117261023746805940236) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961593105864873598986) (lf 117660831580246) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1369121227842879528) (lf 8264898033328603856920) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134155184283858) (lf 8412679184486756958292) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023639) (lf 1044913185855242254) (lf 2023639) (lf 2023639))) (node (node (lf 102815008776339) (lf 1144021519279570988) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 7895990175650529263644) (lf 1531963) (lf 1531963)) (node (lf 9298154428528259072156) (lf 990882084149420068) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841401) (lf 8560289133987883630618) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15100747921) (lf 1117018065000661092) (lf 15100747921) (lf 15100747921)) (node (lf 8523358271) (lf 8412724190796216795166) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132901) (lf 7674476113383164837896) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490077) (lf 120959567364166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (node (lf 1044928033423917192) (lf 136352864796792) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6376005711) (lf 9298023803242437673012) (lf 6376005711) (lf 6376005711)) (node (lf 17248919785) (lf 936825693676109836) (lf 17248919785) (lf 17248919785))) (node (node (lf 14026940553) (lf 1026927927625547800) (lf 14026940553) (lf 14026940553)) (node (lf 103916265447589) (lf 8412553050711841521688) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120885333) (lf 98415417884680) (lf 8120885333) (lf 8120885333)) (node (lf 17114833147) (lf 8707754993589701623822) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241361933) (lf 1035935128759353396) (lf 6241361933) (lf 6241361933)) (node (lf 33539064504365) (lf 9150422815860589019164) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245099679) (lf 1112497972228702268) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304359002337) (lf 120957285662756) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1859747) (lf 774704907478728732) (lf 1859747) (lf 1859747)) (node (lf 17114325151) (lf 900825489865179176) (lf 17114325151) (lf 17114325151)) (node (lf 13208400238163494748198) (lf 7305649318299359805448) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211569) (lf 140752387571806) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92919001391241) (lf 3539315) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477755949) (lf 1135030261064368224) (lf 59927477755949) (lf 59927477755949)) (node (lf 184724396580942) (lf 9150611983537613340730) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056403) (lf 8117459182130410602508) (lf 2056403) (lf 2056403))) (node (node (lf 10182981059645553180690) (lf 1116999920441557020) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1564851) (lf 9298122867041077215256) (lf 1564851) (lf 1564851)) (node (lf 14967087323) (lf 12013633548) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658419804) (lf 9445471640749164757018) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 17044242358287) (lf 1008913531800387648) (lf 17044242358287) (lf 17044242358287)) (node (lf 95509714830349899919687724) (lf 8486466129995403804700) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6510321745) (lf 16577790056) (lf 6510321745) (lf 6510321745)) (node (lf 3195139) (lf 9445732855025110859812) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 1026907586123563038) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559289) (lf 9150548923247225389096) (lf 17248559289) (lf 17248559289)) (node (lf 1621361843598295080) (lf 122054918258696) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3440955) (lf 9445777909713082318918) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3309885) (lf 9445723872015111913552) (lf 286725)) (node (lf 125905692565637) (lf 810740301567524904) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 9298185926231953539112) (lf 1630403) (lf 1630403)) (node (lf 15638257865) (lf 8117459179931387346952) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723149) (lf 1135043455203901560) (lf 59927477723149) (lf 59927477723149)) (node (lf 22549364817) (lf 1117002671636545600) (lf 22549364817) (lf 22549364817)) (node (lf 2007157) (lf 8117504218126684389388) (lf 2007157) (lf 2007157))) (node (node (lf 2080563219) (lf 109964250300446) (lf 2080563219) (lf 2080563219)) (node (lf 2023615) (lf 9150620972045170425880) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 999897532962947084) (lf 16846151899) (lf 16846151899)) (node (lf 139105067180221) (lf 1044919782925008922) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671579279) (lf 1144021520621748288) (lf 10671579279) (lf 10671579279)) (node (lf 106115557187741) (lf 8486511165991677591580) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490653) (lf 936857586157355078) (lf 141302345490653) (lf 141302345490653)) (node (lf 3178761) (lf 14764703792) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 11745419399) (lf 1135001673762045996) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035209) (lf 1144024268058640428) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 78074720927756) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 107215269134347) (lf 112711552868493) (lf 112711552868493)) (node (lf 1360121175480778766) (lf 6420178589958019465240) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 14698569875) (lf 1135030264822464608) (lf 14698569875) (lf 14698569875)) (node (lf 16443547861) (lf 8559982882616152113166) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393353) (lf 1116999921246863400) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 8486258964412544385052) (lf 12953526453) (lf 12953526453)) (node (lf 121510733455517) (lf 891811142845382682) (lf 121510733455517) (lf 121510733455517)) (node (lf 2089087) (lf 8707755000186771390490) (lf 2089087) (lf 2089087))) (node (node (lf 15100797081) (lf 1008923977362178134) (lf 15100797081) (lf 15100797081)) (node (lf 139100905906333) (lf 8412526032412612132894) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876069) (lf 1044956071842349148) (lf 1876069) (lf 1876069)) (node (lf 3326223) (lf 122058407919676) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543626759) (lf 3277151) (lf 1543626759) (lf 1543626759)) (node (lf 89464347826474012186542088) (lf 1135009370343440442) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1794255) (lf 8486529190285791756334) (lf 1794255) (lf 1794255)) (node (lf 2089135) (lf 6936714439023520940044) (lf 2089135) (lf 2089135))) (node (node (lf 927837191354318991) (lf 138551552508028) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 483379) (lf 6862999526919656341528) (lf 483379) (lf 483379)) (node (lf 5839052823) (lf 9150593984532266614870) (lf 5839052823) (lf 5839052823)) (node (lf 113643749955258445950943288) (lf 108861181181966) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 981886983952629915) (lf 1026927929101942830) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001528627387) (lf 900818891990007836) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825498701855) (lf 108863664209968) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023611969) (lf 891802890870849572) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1008911880251736216) (lf 1144040762276560998) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 8523341871) (lf 7822194198753371848744) (lf 8523341871) (lf 8523341871)) (node (lf 1062977070778040484) (lf 7305550239107557474312) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178789) (lf 120960238452816) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188972292462395396) (lf 3178861) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12550774947) (lf 1026937272937513044) (lf 12550774947) (lf 12550774947)) (node (lf 14027448519) (lf 9150620987438333214772) (lf 14027448519) (lf 14027448519)) (node (lf 1007667) (lf 7305757406889440149516) (lf 1007667) (lf 1007667))) (node (node (lf 5570256915) (lf 878288799225069596) (lf 5570256915) (lf 5570256915)) (node (lf 1098981675520925874) (lf 963880281621315608) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120967253) (lf 16577003528) (lf 8120967253) (lf 8120967253)) (node (lf 16846119099) (lf 8707800029585975410702) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861595) (lf 109964250529850) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860061) (lf 9298023790048298139676) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194654) (lf 13959299123) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17249050873) (lf 8117459195324550135844) (lf 17249050873) (lf 17249050873))) (node (node (lf 55528894341157) (lf 109961632940060) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567473) (lf 963880282695057448) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007335) (lf 9127198728) (lf 15504007335) (lf 15504007335)) (node (lf 3424565) (lf 8191291226307494019142) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 8707908152260916215888) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1008898685172187176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027664488512300269574) (lf 6862999537914772619308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016101) (lf 9445624753240890982408) (lf 16712016101) (lf 16712016101))) (node (node (lf 7379454317793767399556) (lf 3219847) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12684992653) (lf 6198808653873847435288) (lf 12684992653) (lf 12684992653)) (node (lf 15101206729) (lf 9150593972437638709312) (lf 15101206729) (lf 15101206729)) (node (lf 8389566565) (lf 9445669791436188024844) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893319) (lf 1144021518340046878) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 7895918118056491204636) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9224371956933029675162) (lf 98415820537870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 8117414153830718210074) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14966579351) (lf 125357748936804) (lf 14966579351) (lf 14966579351)) (node (lf 139100906021045) (lf 8486529180390187106332) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821471) (lf 999907980940656710) (lf 17248821471) (lf 17248821471)) (node (lf 3293449) (lf 17180917808) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3293521) (lf 106501) (lf 106501)) (node (lf 22542605918217) (lf 1135002773273673774) (lf 22542605918217) (lf 22542605918217)) (node (lf 127556839325832) (lf 9372062976718496792620) (lf 127556839325832) (lf 127556839325832)) (node (lf 1639378441399517228) (lf 8707502790911056789516) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 918828891648401540) (lf 107213659177000) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433743) (lf 8264852997332330070040) (lf 1433743) (lf 1433743)) (node (lf 696403) (lf 1135032463845720164) (lf 696403) (lf 696403)) (node (lf 991351) (lf 7305649321597894688782) (lf 991351) (lf 991351))) (node (node (lf 85232590957989897477251082) (lf 878307491996762156) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526441) (lf 6862963500321660567580) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 1044933530176258074) (lf 123709890928797) (lf 123709890928797)) (node (lf 14093884496544902398014) (lf 8560226083593100328986) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10537345169) (lf 1135024766928781398) (lf 10537345169) (lf 10537345169)) (node (lf 9298023808194401632412) (lf 963880282023968798) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 64328745918501) (lf 1062977067421630568) (lf 64328745918501) (lf 64328745918501)) (node (lf 3326229) (lf 7674737350748855124028) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3391845) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 1135012668878323776) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432077) (lf 7822257255745224917044) (lf 14027432077) (lf 14027432077)) (node (lf 139653413453998) (lf 8117306059743079727116) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 114908697059469) (lf 878300893584719896) (lf 114908697059469) (lf 114908697059469)) (node (lf 1532083) (lf 8412526029114077249560) (lf 1532083) (lf 1532083)) (node (lf 122609976533143) (lf 9372063005305799114848) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812360888) (lf 127552879132686) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1946378253) (lf 878304193998700596) (lf 1946378253) (lf 1946378253)) (node (lf 16845856923) (lf 8486313007608072929308) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862875) (lf 120954265763888) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926620958785) (lf 1062939679261065252) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1335331) (lf 702645114417414168) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 6862999535715749363752) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 693629112627183624) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 140751448047696) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454791) (lf 3309933) (lf 92918464454791) (lf 92918464454791)) (node (lf 12483657890) (lf 1008923973939626070) (lf 12483657890) (lf 12483657890)) (node (lf 14966972615) (lf 1008916280176803898) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 114358605185036) (lf 2007267) (lf 2007267))) (node (node (lf 945853788618670227) (lf 878307490923020316) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 417831) (lf 7896161310237346398232) (lf 417831) (lf 417831)) (node (lf 1549304248956272724) (lf 1112516660436992008) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 70926889607261) (lf 9445777878926756741134) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 121508719730843) (lf 1035935129162006586) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221912093) (lf 1135017067730141212) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 14765416540) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 9445624768634053771300) (lf 17249050817) (lf 17249050817))) (node (node (lf 88255274414891845003001860) (lf 1026906486611935260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806492703664705601584) (lf 1117002670025932840) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 66527500755045) (lf 103363220307976) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408183) (lf 8560280150977884684358) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 3154452519) (lf 1134999474738790440) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 7084387488397454164012) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899561) (lf 8707800026287440527368) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 7084252369413516525592) (lf 130304812884133) (lf 130304812884133)) (node (lf 8265082710607389065360) (lf 1026937276695609428) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564533) (lf 8560289126291302236172) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546503) (lf 878304193193394216) (lf 10671546503) (lf 10671546503)) (node (lf 3825639449) (lf 9297870667660967264284) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057693) (lf 9530433550) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 120956614574106) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87421577519247) (lf 139651400097918) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138605) (lf 9298275991627431346204) (lf 106115557138605) (lf 106115557138605)) (node (lf 17248821457) (lf 1112518863621029958) (lf 17248821457) (lf 17248821457)) (node (lf 3244301) (lf 1044949469739221040) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3277145) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 1135006071808557108) (lf 57727649128485) (lf 57727649128485)) (node (lf 876623) (lf 8264979110216524578862) (lf 876623) (lf 876623)) (node (lf 15906676909) (lf 84671790792716) (lf 15906676909) (lf 15906676909))) (node (node (lf 43433863667727) (lf 107215269789760) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416622125) (lf 9297870665461944008728) (lf 35737416622125) (lf 35737416622125)) (node (lf 14765695186) (lf 1144050658216755320) (lf 14765695186) (lf 14765695186)) (node (lf 2040055) (lf 9529851918) (lf 2040055) (lf 2040055))) (node (node (lf 102814874558611) (lf 1035935128222482476) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622825) (lf 6641611578635998052380) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 16577232932) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114587327) (lf 8560280126788628873242) (lf 17114587327) (lf 17114587327))) (node (node (lf 15100780689) (lf 1135030264486920288) (lf 15100780689) (lf 15100780689)) (node (lf 4362592315) (lf 1144024267119116318) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425509) (lf 630578717843881992) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277083) (lf 8707755018878469062716) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11208351879) (lf 3408231) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 123158725263456) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472298815628) (lf 9297996781644673400884) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2105577) (lf 846753699786522636) (lf 2105577) (lf 2105577))) (node (node (lf 9731940489) (lf 954870333587488792) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 900822190256504856) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 806222407751811080) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8523849851) (lf 8117459183229922230286) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129237069837) (lf 963877534721294388) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026797) (lf 7822257242551085383708) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862863) (lf 12617441340) (lf 140202833862863) (lf 140202833862863)) (node (lf 14167680481138641207360) (lf 8707709969688055742500) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1351843) (lf 1134990678645768216) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 7822257249148155150376) (lf 17114325179) (lf 17114325179)) (node (lf 13208400238713586335782) (lf 9445426594857286320136) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3440943) (lf 140752253354076) (lf 3440943) (lf 3440943)))) (node (node (node (lf 110510650499205) (lf 3359091) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 1026943870007279712) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972559) (lf 9150539925943575281722) (lf 14966972559) (lf 14966972559)) (node (lf 2023651) (lf 129751768203276) (lf 2023651) (lf 2023651))) (node (node (lf 5704687645) (lf 1008913529384468508) (lf 5704687645) (lf 5704687645)) (node (lf 1515687) (lf 8265105198911463276568) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 806229005090111500) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492541) (lf 7674584209669826576410) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121508719730829) (lf 109964250579008) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810925) (lf 9150539909450900865052) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338129) (lf 14899142750) (lf 6510338129) (lf 6510338129)) (node (lf 17248821441) (lf 8707854084876131860516) (lf 17248821441) (lf 17248821441))) (node (node (lf 99517413499043) (lf 954849992085504030) (lf 99517413499043) (lf 99517413499043)) (node (lf 17248559295) (lf 8265096200508301541416) (lf 17248559295) (lf 17248559295)) (node (lf 1621361843598311524) (lf 108860778528776) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522871) (lf 8707863110767084290118) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 11745435815) (lf 954857688666898476) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 9298023798844391161900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835670185) (lf 8560289124092278980616) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9887652997285959254020) (lf 3441023) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 8486204919017992585240) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1026938376207237206) (lf 14430150867) (lf 14430150867)) (node (lf 16712114357) (lf 693632411162066958) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 963877533915988008) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 6862945485923151052828) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 1044933529370951694) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345000124) (lf 140747824168986) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12953313437) (lf 1035944475614822484) (lf 12953313437) (lf 12953313437)) (node (lf 139101174472877) (lf 9150341752166807830558) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913024035) (lf 1062963868517138483) (lf 6913024035) (lf 6913024035)) (node (lf 3162383) (lf 1044957166320730160) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3277149) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 954865385248292922) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695949) (lf 1008916279371497518) (lf 1695949) (lf 1695949)) (node (lf 1135037413527748780) (lf 8191048000041778364428) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87420906365063) (lf 123158389719136) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369129474381430828) (lf 8486258962213521129496) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16376365269) (lf 9150548947436481200212) (lf 16376365269) (lf 16376365269)) (node (lf 2039929) (lf 1062927584633159694) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820755) (lf 878300895061114926) (lf 120407194820755) (lf 120407194820755)) (node (lf 11585104751533025091634) (lf 8264925057125391384604) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976408625308) (lf 1153019921904435236) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023841377) (lf 9445732849527552720922) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15101075609) (lf 1135032463510175844) (lf 15101075609) (lf 15101075609)) (node (lf 4228341807) (lf 8486511167091189219358) (lf 4228341807) (lf 4228341807)) (node (lf 134705812644005) (lf 8707493781512778776584) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359007) (lf 122059079008326) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 138551888052348) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436465167) (lf 963880283500363828) (lf 5436465167) (lf 5436465167)) (node (lf 17248919761) (lf 990868890009862156) (lf 17248919761) (lf 17248919761))) (node (node (lf 936828446616682632) (lf 1035935126880305176) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025317) (lf 8486340027006813945880) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167513) (lf 846775145363636232) (lf 5839167513) (lf 5839167513)) (node (lf 16980599003) (lf 9445624756539425865742) (lf 16980599003) (lf 16980599003))) (node (node (lf 6241624093) (lf 1116999922052169780) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504349) (lf 9297996768450533867548) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612319) (lf 990895284127760444) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249067257) (lf 122056797306916) (lf 17249067257) (lf 17249067257))) (node (node (lf 1351717) (lf 783712106733486108) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 15638257891) (lf 7674584199774221926408) (lf 15638257891) (lf 15638257891)) (node (lf 3260721) (lf 129757942218856) (lf 3260721) (lf 3260721)))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 1144037460319125600) (lf 59926672416781) (lf 59926672416781)) (node (lf 184724396580942) (lf 9150620990736868098106) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056371) (lf 8191246158425383026700) (lf 2056371) (lf 2056371))) (node (node (lf 10182981059645553131524) (lf 1135014318951071772) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1466535) (lf 8486511163792654336024) (lf 1466535) (lf 1466535)) (node (lf 14832853203) (lf 16577036300) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658419772) (lf 10335158298) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52228882915343) (lf 1026927930309902400) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919622172) (lf 9150548916650155622428) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8657838173) (lf 15839158380) (lf 8657838173) (lf 8657838173)) (node (lf 3227907) (lf 12616958000) (lf 3227907) (lf 3227907))) (node (node (lf 99517145063557) (lf 1116979578671136798) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 8412724196293774934056) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257893) (lf 127552476479496) (lf 15638257893) (lf 15638257893)) (node (lf 3506491) (lf 9445795924111591833670) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3326269) (lf 8560289163674697580624) (lf 155655)) (node (lf 125906229436549) (lf 837761899331797032) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 9150620980841263448104) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 8191246156226359771144) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454313395251101828) (lf 3473785) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992677) (lf 1144050654458658936) (lf 12684992677) (lf 12684992677)) (node (lf 14027432137) (lf 1135017070146060352) (lf 14027432137) (lf 14027432137)) (node (lf 8389599349) (lf 8191291194421656813580) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838725143) (lf 954870333990141982) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 9298194924635115274264) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 1044912086343639052) (lf 14967070875) (lf 14967070875)) (node (lf 139105067049149) (lf 1062934181702926362) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12819095707) (lf 116561655914580) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472891) (lf 9150593952646429409308) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321437) (lf 1112503470458011718) (lf 15101321437) (lf 15101321437)) (node (lf 3211529) (lf 14898937904) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 15503515783) (lf 1144008873016803372) (lf 15503515783) (lf 15503515783)) (node (lf 127557309112518) (lf 9298113870836938735660) (lf 127557309112518) (lf 127557309112518)) (node (lf 68726792478821) (lf 7305550241306580729868) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 112711552966797) (lf 107212585435160) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745419407) (lf 6641539518842936737816) (lf 11745419407) (lf 11745419407)) (node (lf 8043744303020015894674) (lf 1144037464077221984) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443547829) (lf 738668407435853838) (lf 16443547829) (lf 16443547829))) (node (node (lf 101165338640520) (lf 1135014319756378152) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416622761) (lf 9150341751067296202780) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766813) (lf 936847139119169562) (lf 139103053766813) (lf 139103053766813)) (node (lf 14093889002893577470014) (lf 9445624763136495632410) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 12953313425) (lf 1026938375871692886) (lf 12953313425) (lf 12953313425)) (node (lf 7084401006900703232156) (lf 9150395795362336374814) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 59930162520101) (lf 1153042462899437660) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195157) (lf 127555966140476) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 89464347826477860678582280) (lf 109964048859200) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794243) (lf 9298194936729743179822) (lf 1794243) (lf 1794243)) (node (lf 1695919) (lf 90169349013516) (lf 1695919) (lf 1695919))) (node (node (lf 927837191354310790) (lf 139651064135806) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 417827) (lf 7084360455804573614104) (lf 417827) (lf 417827)) (node (lf 52232641470535) (lf 9150621006130030886998) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303956283625) (lf 114358739402766) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 981886983818403986) (lf 1035935128356700206) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107355) (lf 7896017197248293535772) (lf 12685107355) (lf 12685107355)) (node (lf 69825364418591) (lf 114361222430768) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590881) (lf 936838887815643172) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1008911880251736208) (lf 1135043458626453624) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8523341855) (lf 8412490009113151242280) (lf 8523341855) (lf 8523341855)) (node (lf 1099005867797004452) (lf 7674485120582419595272) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195173) (lf 122059750096976) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061028098481635332) (lf 3195245) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102266259734690) (lf 1117009265485086804) (lf 102266259734690) (lf 102266259734690)) (node (lf 14966989007) (lf 9298276004821570879540) (lf 14966989007) (lf 14966989007)) (node (lf 111830139851395718072385586) (lf 8117414146134136815628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 878294296783290396) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319140) (lf 1008916277895102488) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510256153) (lf 1112497968739041288) (lf 6510256153) (lf 6510256153)) (node (lf 1144052860663316666) (lf 9445669792535699652622) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14832345243) (lf 954870335869190202) (lf 14832345243) (lf 14832345243)) (node (lf 35738221977645) (lf 1008916278163537948) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161129118) (lf 13960110160) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224751841) (lf 8191246171619522560036) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88253503491431971867082756) (lf 954848892573876252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862534705) (lf 1008916278968844328) (lf 70922862534705) (lf 70922862534705)) (node (lf 15503777959) (lf 936823494652854280) (lf 15503777959) (lf 15503777959)) (node (lf 3473717) (lf 8707800060372300988486) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 9445795929609149972560) (lf 1106053)) (node (lf 8412526037914533249156) (lf 1026913083681701928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736546106338197510) (lf 7084360466799689891884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241481) (lf 8117504215927661133832) (lf 15638241481) (lf 15638241481))) (node (node (lf 106507) (lf 3375485) (lf 106507) (lf 106507)) (node (lf 15906349229) (lf 6420169582758764707864) (lf 15906349229) (lf 15906349229)) (node (lf 123709085524113) (lf 9298167925027583557696) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389566549) (lf 8191345237617185357836) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429659287) (lf 878296496611885096) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 8264852999531353325596) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 846775145766289422) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 8560136011600552755226) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12819095695) (lf 126457260564582) (lf 12819095695) (lf 12819095695)) (node (lf 103916399599773) (lf 9150611967044938924060) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345474257) (lf 1044943977214443590) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326217) (lf 999907975236206640) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 837768496401563700) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249747592) (lf 9372080991117006307372) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1639378441399468076) (lf 9445372553860781031436) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 918828892453732493) (lf 107213927612460) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11745419407) (lf 8412426949922274918424) (lf 11745419407) (lf 11745419407)) (node (lf 7852499029) (lf 1144039663100477540) (lf 7852499029) (lf 7852499029)) (node (lf 1040503) (lf 8117306060842591354894) (lf 1040503) (lf 1040503))) (node (node (lf 85232590957988797898440714) (lf 109964250415148) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526425) (lf 900814493943431196) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 98417296932900) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249067231) (lf 8707800036183045177370) (lf 17249067231) (lf 17249067231))) (node (node (lf 12953297049) (lf 1026943873429831776) (lf 12953297049) (lf 12953297049)) (node (lf 9298010295745849426076) (lf 1008916278297755678) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 107598678076773038304280612) (lf 1153049059969204328) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162395) (lf 8117459208518689669180) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11208302727) (lf 3457381) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 1144019868133081152) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611405) (lf 8264979113515059462196) (lf 15906611405) (lf 15906611405)) (node (lf 1941737) (lf 8191093036038052151308) (lf 1941737) (lf 1941737))) (node (node (lf 9731956873) (lf 878304192119652376) (lf 9731956873) (lf 9731956873)) (node (lf 1466531) (lf 8486313005409049673752) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951430) (lf 9372081019704308629600) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 129751902421006) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4093878299) (lf 878307492533633076) (lf 4093878299) (lf 4093878299)) (node (lf 9224227824150620029082) (lf 9150395794262824747036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195679) (lf 129754385449008) (lf 123710025195679) (lf 123710025195679)) (node (lf 14167680482238421467232) (lf 103365099356196) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 6644080675) (lf 774702708455473176) (lf 6644080675) (lf 6644080675)) (node (lf 17114341567) (lf 900818892795314216) (lf 17114341567) (lf 17114341567)) (node (lf 57731273482311) (lf 84671522357256) (lf 57731273482311) (lf 57731273482311)) (node (lf 3326245) (lf 122060555403356) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92919001325703) (lf 3342701) (lf 92919001325703) (lf 92919001325703)) (node (lf 12483674274) (lf 1117010364996714582) (lf 12483674274) (lf 12483674274)) (node (lf 1695943) (lf 1117002671233892410) (lf 1695943) (lf 1695943)) (node (lf 2007251) (lf 120955675049996) (lf 2007251) (lf 2007251))) (node (node (lf 3557007385) (lf 109964250284060) (lf 3557007385) (lf 3557007385)) (node (lf 93696104730989123072213014) (lf 8265096191712208519192) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1549291054145634328) (lf 1062947927477813256) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727732019293) (lf 738675004505620506) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12684861581) (lf 1116999922454822970) (lf 12684861581) (lf 12684861581)) (node (lf 68723839311917) (lf 1144024266984898588) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510338141) (lf 16577691740) (lf 6510338141) (lf 6510338141)) (node (lf 141304224555201) (lf 8191291207615796346916) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88255274414894044227608580) (lf 1116978479159509020) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11806492703664705568816) (lf 1135017068535447592) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 57731273498665) (lf 7305757404690416893960) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424567) (lf 8707854103567829532742) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 6912548903) (lf 810742500590780460) (lf 6912548903) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 9297996777246626889772) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016073) (lf 9445669789237164769288) (lf 16712016073) (lf 16712016073))) (node (node (lf 1206980094170578948) (lf 3539325) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130303739076749) (lf 7822122132363240767512) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1135023667752697940) (lf 5839167571) (lf 5839167571)) (node (lf 16980582645) (lf 8707863078881247084556) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429708439) (lf 878307491728326696) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 9371657643955939688476) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 16577052686) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 122056126218266) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140077751713934) (lf 963886881576763476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557138589) (lf 9372062967922403770396) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564942032) (lf 1153030368271532102) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260685) (lf 1062963868517138480) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074117765) (lf 3178845) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 1144013271063314484) (lf 31338833158153) (lf 31338833158153)) (node (lf 647179) (lf 9150422825756193669166) (lf 647179) (lf 647179)) (node (lf 16980484301) (lf 7305604284502109274124) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961593097067773902854) (lf 13423370384) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416622121) (lf 6641584554839210524696) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184283858) (lf 1144052857240010876) (lf 134155184283858) (lf 134155184283858)) (node (lf 2089207) (lf 936826793187737614) (lf 2089207) (lf 2089207))) (node (node (lf 120407060603027) (lf 1116999921515298860) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622809) (lf 6862972507520915324956) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 891811143516471332) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445881521099733975230) (lf 8707854079378573721626) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15101075613) (lf 1144037463741677664) (lf 15101075613) (lf 15101075613)) (node (lf 4362592303) (lf 9150539910550412492830) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681061) (lf 76974940848136) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326235) (lf 9445624781828193304636) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13355835527) (lf 3424615) (lf 13355835527) (lf 13355835527)) (node (lf 828755251310133384) (lf 125357748519012) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 7822284277342989189172) (lf 1695823) (lf 1695823)) (node (lf 1908945) (lf 9395634188) (lf 1908945) (lf 1908945))) (node (node (lf 114908697043081) (lf 963877532842246168) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074917) (lf 7896044216647034552344) (lf 4094074917) (lf 4094074917)) (node (lf 9076798001593970114710) (lf 806234502379896840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 8191246159524894654478) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569883) (lf 1008913530995081268) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026781) (lf 8264979100320919928860) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862815) (lf 16577429564) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304359002361) (lf 108862657576996) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15235063971) (lf 711654512695427100) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 8264979106917989695528) (lf 12819226783) (lf 12819226783)) (node (lf 108203214755541699262988326) (lf 6936714436824497684488) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457327) (lf 127558247841886) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92919001325701) (lf 3391859) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416805) (lf 1035951069262037088) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695887) (lf 8412724206189379584058) (lf 1695887) (lf 1695887)) (node (lf 2023635) (lf 140746884644876) (lf 2023635) (lf 2023635))) (node (node (lf 10182836931263069306884) (lf 1026927927893983260) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1515671) (lf 8412679151501408124952) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 806234502648332300) (lf 6376087579) (lf 6376087579)) (node (lf 70926889361469) (lf 8191093043734633545754) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 990895282651873420) (lf 954870336271843392) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570810909) (lf 9298113862040845713436) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838175) (lf 16577708126) (lf 8657838175) (lf 8657838175)) (node (lf 9482770506747171569856) (lf 9445723847825856102436) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 125906229436579) (lf 963857191340261406) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953559225) (lf 9150539916047970631720) (lf 12953559225) (lf 12953559225)) (node (lf 1621353597059760168) (lf 114358336749576) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3359035) (lf 9445732873716808532038) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 11342766215) (lf 1008900884195442732) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035271) (lf 9371810775139363586092) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 9445732839631948070920) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189316623) (lf 9150287705672744402968) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 1117010368754810966) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 84671925010446) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410057) (lf 1008913530189774888) (lf 3825410057) (lf 3825410057)) (node (lf 3825541145) (lf 900812294920142876) (lf 3825541145) (lf 3825541145)) (node (lf 12839492372788973043740) (lf 1153019920428040206) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513899808129212) (lf 7674737332057157451802) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15100797085) (lf 1117009268907638868) (lf 15100797085) (lf 15100797085)) (node (lf 103915996946589) (lf 6862999530218191224862) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 1062963873282097232) (lf 15504023779) (lf 15504023779)) (node (lf 3211535) (lf 108864268189756) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543577607) (lf 3293533) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999369) (lf 1008908580776837178) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679555) (lf 1117002670428586030) (lf 1679555) (lf 1679555)) (node (lf 2089191) (lf 8707556834106585333772) (lf 2089191) (lf 2089191))) (node (node (lf 96217938927759) (lf 125357412974692) (lf 96217938927759) (lf 96217938927759)) (node (lf 1369129474381430824) (lf 9150341748868272947224) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1761367) (lf 9150593983432754987092) (lf 1761367) (lf 1761367)) (node (lf 8121131113) (lf 103363622961166) (lf 8121131113) (lf 8121131113))) (node (node (lf 120409073901723) (lf 878307492130979886) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665754) (lf 9150368772665060474908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 103366105989168) (lf 1826911) (lf 1826911)) (node (lf 70927023841345) (lf 9445777885523826507802) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15101075601) (lf 1144039662764933220) (lf 15101075601) (lf 15101075601)) (node (lf 4228341791) (lf 9150620975343705309214) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079461) (lf 9445363544462503018504) (lf 134706081079461) (lf 134706081079461)) (node (lf 3440927) (lf 127556637229126) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 1044936279962452104) (lf 139651399680126) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6375989319) (lf 1144024268595511348) (lf 6375989319) (lf 6375989319)) (node (lf 17248886993) (lf 999876089398820876) (lf 17248886993) (lf 17248886993))) (node (node (lf 1204243) (lf 1116999920173121560) (lf 1204243) (lf 1204243)) (node (lf 134702859460773) (lf 9150422813661565763608) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967255) (lf 9127223304) (lf 8120967255) (lf 8120967255)) (node (lf 16980598971) (lf 8117504219226196017166) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 1135014320561684532) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860085) (lf 900825489059872796) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 1044938479656304700) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358969537) (lf 127554355527716) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 29140078370853) (lf 810733704497758236) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356260913) (lf 9150449844055423057960) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638257863) (lf 8117306057544056471560) (lf 15638257863) (lf 15638257863)) (node (lf 3309873) (lf 140753058660456) (lf 3309873) (lf 3309873)))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538124849165) (lf 1117018061578109028) (lf 33538124849165) (lf 33538124849165)) (node (lf 22549241934) (lf 963880284305670208) (lf 22549241934) (lf 22549241934)) (node (lf 1859795) (lf 8560181039900245147660) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645553180676) (lf 1144021518205829148) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1466519) (lf 9150593950447406153752) (lf 1466519) (lf 1466519)) (node (lf 16846135515) (lf 891811141905858572) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658288700) (lf 891797393312710682) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551960982613777399830) (lf 1035935129564659776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 95509714830349899516968988) (lf 9298122869240100470812) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010313297) (lf 16577822828) (lf 70925010313297) (lf 70925010313297)) (node (lf 3318163) (lf 1062952873400696880) (lf 3318163) (lf 3318163))) (node (node (lf 125906229469349) (lf 1134993977180651550) (lf 125906229469349) (lf 125906229469349)) (node (lf 1597507) (lf 8486511172588747358248) (lf 1597507) (lf 1597507)) (node (lf 136904835916005) (lf 129751499767816) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522875) (lf 8191345275000580702288) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p32591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219c21a862d1c163a0489ac027013144ce24282c1226343cc416512f886a444a896c6bb0d6e15aa895c56d030214e2894c441087a1aec35b8560a24f0754011511f8c7618dc1d850ff812e1e443c9888b111a1ebc3c3812b000e01920c0c581223e060422d845d1da23f6c02b843d032243fa88fc18108b216047e150fb804e019287bc34702891ed643887b4a1eb026c3c88bfb91161ebc096833b055a1c2e135826f03aa0a6a0c0d0fb21ee1c2c87a845d086e10d4219856d088210f488f8ecf1d7e1cbc32a82850ace3b340bc81891d3e054c85c809b0c5a18ac3cc87910b56211c4458eab0fbe1ebc096833b06b20754137829d057a3ad2082c12d025e04145fd8180a24b0ab488ec1d504dd43de87d845d0ada110421e90f708a2447471250f7a1f611742b68441087a447487b51238e5e159a385d0fb21ea15b423c809522461152380c7010e161a0a891c441087a1cbc2b0870f07f205cc3bb853722431a6c836511f8ada43ec220843d223b1cbc0c88566a23708d482a511995d613ac65a5117850e44560ea820ca1732194436888b108e1ebc3cc90b8a227441c04c51118df20a140af910f8c5a40b404d510d87ea0fec186510b887e442616882cf0045441e816862ca20b438480e51038c82030a880c1250109414e013823d20a543ee22c845b08ba10f47658fbd00ae43ec87fc2ad018d43ee22d90fb08b23ef422e8ecb00ae10f487f80c30caa3e1c22d90f51fb21144738827d08b23ef422e8ecb00ae35dc21a856d08f2110421f843d0316033c0cd8dfb0862009c04c84170f321344423849d10da14dc374862ca1ff116c22e82ad1d9543f63228776a1f7116c22c8fbd08ba3b2c02b90f508f210f422a80cb21f30ab406150f58ca243d287bc57b1d9143d6227857b0b023f52879c8470fbd43c63978560a1df06442b150ed905e210423e84330a3543ae87590ed0aea15ec80850eda1d640142b7900aa1d715dc2c0857d1ffd43a600890e788a602c2872c40520420c3420c841b043611b401184a309a1438e2278448a1c3062c0c7830ca1bf085c8094569908e21b22b2c569088a159286ec6430891436e08984d08dc71adc1ea86e28e6f1adc39b50d987221b7c38d50d785960ca417250d580c61e763ce888b0f09434e17b82f3032d43462c38538a19f0264866c47d21971e6c404882e95ff1ad457f478990fa1e22369c6b50662185c36950c98d6a1b4a863c88d10cd410635a9040a18b0cdc82050c38c3242fa19fc2c502520cfa860c2c5067d42fe35a83350d9942f627b817d025542ee070812aa173025c001812aa16f04ac85ad0310f212bfe30e8afea167045c858c49d09a542be40d887d0f4142b6421888b1049204e4098815112d1f9644287e48fef22643fb50ab8c0e429a854c32704b9429e11085e8a0f31ad483c50a582fa3f5a83cc33520f1428e35a86150d99426616283bf02521ab419181032131428635a83350d2e1864366509f8c3221d2844c69f211118463088210a13b0cb484dc3cf07f942660bf8bfb85de2fec3df47e982ba38ea3c0c7810fd1425e1658399064a1a8c17247d190e61f4284ac6390e3d220e442888285d30b2c17450938c1e42462488660a11f1b6c38d508d85960c94172508b8c6a083a844c6310e35421e3f18880a10b1a8c38e50838f02204a840c14d1d1d21664398858a0ff1ad434c907d05ea1b3243ac6b50d3a0cac36647838f0621d4333507d8b3e17a23f1c8930fc51b8e37187368fd71e0c3f582eea0f7202c429c89910a541e634b86cca0ef1a9c1735075859a1adc371868285c70b2c17142e785960b9a839c6d7067b0b1419e507183aa09a2837c333021e049a3d5c8710f5541b624e84b88e4714040a142e185960b8238fc7230cd61c7a835c6bb021e127426850698d6a1a64579503d876e2fd61f78be185de40f440545cb8d6a2fd22e2c5c50cda172a5efcbe117ba1d045ef50678d4a1702832c33304b9218601b902a8eff1dfc4305063852e114c01b80aca0c30cb412e905f86020ff282ec3310da530063ea8bfb910a1fba20cc40508312fe635a8aff866a1b4a57cc32d0666072225ec6bb089212842ac86e109a20c0c39b44b5896a19bc25e47d78cd619ec259425f90e61f5a12dc25b05ea097a579c3350da12bbe5778af315f2136457f4bf7866e1b4a5fac3370da12fce5f98bfb180213645fb4bf397e62fe426d8bf497e7137c2728bf295df416c57a84db15dd416e26f84e515d941662c58568a0af1a643655055805e09d4829c099057641463c9888d0fb5413e3cb904d90e220f2825c02b047601923e6c8470f9941262818682a08f141c2245045843609623e4c02f0f9202660478098a087010c03250418d2e1b3a05cc091017140fe4498876902f222c40b503d91321faa81dc049017140e61298086a0470f6c36d9022a06f1e4481ac88b0f3940ce091830ca063222c3d7502f8f6222343cf502d90da211c3cc502b889a02b23e4c1eb0f2a21f43e4502988d6030a813c5ab0c554096288868f0dfd408e35b85570eb61cda810c6b904420c3280fc3d50dc60d3a80ec477018d406e199810f09a6405c093846d00a2020420c4af189ca13ac26f8af0a033028414d4cbb86220b0c0f2836705b12bc65788cbb202f043c2684cc78d621acc663501580b21072809c5990ba9) (ReplayFast.packedGroup 6 0x29ec7de86d3150a1d0454486450aba28b405a89fe9157115c8c084630b2219647de84fb0892101c45a918511622eac05a88aaa30b0aac32283fd0ac20bdc17c84d2a303112c32c871f144a2934243829b03aa44dc8bac3fd22d70f24155826ea2871cd42b35137806a0494127808c9ff317648b683e51c1719647e14e079cfa38167fa91111fd5380e21b84351d063ff48888ff09b8b3b6c7018e2696cb23942ec87b722da115c21b8435226e371444684630fb6381c2c59175057a0b0414e80b50cb22d9432b8bb3175636e411e8fed1cfe44447fc4bab89f62eac224819d11692ece455914313fd2d96225871f090e2972472c5d90f6e45b422b80db226e22343ed8dc508c6381c2c588e502962d9415e829d016a19642458bab0e3e2ecc0d38491190d2ece2488bb29b7310dc21a8db91c1644447024bab89f614e429a84490d42008438d86df04dd2d962ec916d01b645aa472c5d90f6e45b406d8dc508c6381c89b888d0fb6115c8c08bab22ea0af405a88e5089213ec32c871f16ca069c58a48e591ca069c47651758bb245b48b5c3e50cb245aa5d5d1810bb21edc8b680db1b8a44dc44687db08ae06cc0cd865922d60f9415e80b51756240c8ba51818bb2122c8b64dc59db6389c8a88dc4a2db39e40ac916c9f6f00dc7db517f88121a0a8bac4490a4e1c7a8a1c71f09f6112285dd0bb0c593ed614490709f5f07541044fad8f5e42e27a8c16322ea02aa400c7db111a20025fdc5730a3921b619683fc90cb10dc219886510da222c42387af0f3204ac001809c8f6f176422b8bfb0196450c7d6844d22fe450c5fd85d91f5a3ed405984351f5e05e40c28f0b21723d443db862d101221ba7d7c0cb08ae10d4219916901823ebc007902b04e245e6316917790d63996438883d1cc9450e5fd80cb0bb2115c8a1814b230245dc0c2814f1e3d45de0a580cb22d203047f18017001e055c0558f1f22eb11040a151438bb22fec8a180cb086a45d40bc8185230a45e43168f2521721ebc44587d9230e45da8bccbfb019617648a1917502f206148c28867111a1f6c8bc9187889a032c39c83e5057a0a74814800f227a02ac38f819d149945e6432888b0f5e42e48bc518588ae10dc21a84331fce3c7c89fc62d10ca222c3d7913f025945d65fd9173819645ca732c4b10a3d2fee5fd8fb51cca09f4701c02d225d2fee2ec8fb117f6380c8ba8185230a056471b518581a63ec421a81531d0218b4433888d0cb2195c3ed8e831cfe0ab41f290290582012c11e8db8a30739f40a98f20a2eb17647d88bfb2306380e22b8e791c06054c8a381851e3d380e7f38e7922a2380a5fdcfb10bb210dc21a843322da034c8c28179030a2fec3168e811e4a026c3c8888b0f5e45d25fdc43710da2fec4238e370f32026a8c2c5d91f62460c8b6516ba2d638328c1c0d322e5381e7fa8e7d22a2381a8b7c19122dd45fe0a5917ea30311348bfc0ab22fb003c87c517b8022051a8bcc6591e4d45de32c8ffca2eb0ab4096902906760064137517388ae45ba8b6c437086a3f9c8878e78a2c70a2443050bb886e10cc85d5149806e07548b150bb90ca222c3d790baa28709c4139827b1ed63f9c06688609f6309ec13c8e809b3320243cd45d9886a11747a885d91b323b6c760862d10ca222c3d7845d08b63b5c0c48ea1029e117422d8ed703123a840bc90b89b3317640bc845b086e10cc0c881851f6244e4790886511161ebc8a18d991cf9450e22b84370866032c89f814f025944fe19d82ad04de006406150b9886e10cc85d4fb7851202c26f7c7db05792fee21b843317f621926ccc153217120e644688389ab709bc010844899cf00648a745d988ba3d4422d8457086a10cc8a185d91db63b5c76e8ec122ba1cbc3168ed510d621c441e858d0ace141c75081570af614722ecc45d1ea2450c22d84570bb23ec47db8fb51ab644fc8a3858d1bde159c2b291510a06366473245d988ba3d448a1845b08ae10dc21a91470bb2382c7038ce71c1a457c2c6872f1c0a159c2b291110a0636e46ccc0cb01821cae02984d28bb3452422d845d1ea2450c8b6847908ae10d47fe8d990e3e45ac31680cb10ce0314446829d0cc2190432287db0bd62a0c54482bd0576085c2ec83bb0e56215c442889ca29311747a884572292032c8b7c2ad0189452622b9149111a1e1c8b78e81004e45c615680c700761954032823d1ff145be8a88e6aa2db115c8b4916b22ba3fd48a88e7ca2d73ff48a88e82a2d3032c89e9167801e03028b2c86b209a14728b1c2890411458627d8566a2bf381c706915d89f61cbc2c285669ea33d4476d827b1d813d46138915d1f6a09dc8ad8f50a2bb09c4139827b1ed6456e1569070a2b3161c228817109f6159c29a85390e66455e350871aa2ab012c06480c0a28710d48a1862d10ce22348a9c82722954546013912ea287117422b8edb1f6a0f948a880cb0182003c89e8fef0afe450a8a8cfb508ae3a048a4888d0fb60af414e80c7002e00640258e0b004e02643cc8847100a453c0a5815f02a63fbc3918f24a29f0df48a6c33b04dd452e2c08484a293115c89b91478096033c06051439f6a05748a151458a0e050a8a1c4330a3a20f4438882b090945063cd8809105e121289fc72f1f6d44e621a8ff522723ec289ec451019644ee0b880aaa27309ec31651378f26)) (q (ReplayFast.packedGroup 6 0x45743f087a890cf056474547e19b16115c21a86f50c5a4544437886710121f82540c1c703860cbc1fe48678296362c15e829d018e005c0a1814f1c711ea60ac8e8c87c7115c8a383e507c636ec7088e1702be457470743e386e20f946c584570f520f8c433915102be400a433ce851d1a055c54085071c711ea6743915120110f8e22b915d1d1a4544807410588ae451c05a84591b16117c21b8435020a36ec7088e1507c6444470743e388ae451c21b843522ba385c1efc6f5221d041605a810507c611646c58457086e0f7c8018e8b01361e6442387df100a0af414e80c70032453c37b8f7087bf02d408283e308b2362c22b84350f520f7a401c00f1fd91ea622c8d8b0dea3dc21f1c4591b16117c21b83e31d0e40248a8809b0dea1e6480588470fbe0b0411e8655200d0f8e22c845722ba3f2c22c8d8b08ae10d47d883df8c5a219c435888d10e21f6c40182bd053a339c063410588ae451c05a84591b1610dc21a87a9020a36ec70791111c29041605a84591b16115c8a387a908be10dc21a8fe7016a11646c58457228e1ea41ef83e307ca118422f843708663dc48008d9d1b423a2c80780271502026c28387910f263cbc445888d1fd61ebc3c38105045e410a800c0b508b245447364f7188b210dc80086f91d16403c013809b0f2619544468f712019400622c84371d0a4014013809b0f26195444690011ee31e1c7fc47a987ca117c22c84570f5238448ae8e169b1709ec7b847a987ca0f7422f8459086e42e4743900920164544013859301361ba41ac87910f2a222c43e87af0f52362c79581670a0214dc39181c50952037c08e80f89b1710dc2198d8aa1730f9422c845722ba3f32859c4591f4142c62d285fa9ffb45943164ff9847a410a7fad125053521de43b86669c0b3814326826f0caa076c0ec85e89fdf00641064fed803208227f5c33b13ab0ab44ea4fe79ffe3a1c88890088f8321243e04fe38c8a356a7b8c27104e6456c7b84fb188b21bd47e64fad8c8a159a6f7c867111a37ba600c2ef18020a927b5c8710f153da6258851a9db720e44134e0b90ce22344134e05853a0af205ac0b51f3d36e63c387a7911a1e9a395c03b00c902d67e080b50dea382c3954d95945a1a0a6c9c87d0f51362e070812e9b1308f46c3c12100d300a40344a7183aa083a516c409089122ae02580d1018121860ed80228e5702d437484570e5622ac7f38a2d0dea21847f284631b2e3b4a430cfe908a213ec2c285330b0a13ec6c3845722ba1cbc43048ab8e5602d422b845d08b636e44558e0514e21ba40658191018a030402a80531b121be46ca8d931db63ff26c4c1911b12362c7f88edba21a0ac42c6872f0eee072419b830c9c0b3fac37c8ff49c07012c06480c29b73116c22e872b016a1ba422b845102e22ecc76b8d97a27a032c8be4bb389f64342541c6bb21611ede156864c8e5702d422b8437086a3ec439587b7145a117422d88ab14e2380c5418191228e36e401380990f2622343c38bb3222245c25d9c457055a031c01d86551c0e3fb2541c437086a3812540c19111c929c637a86f71fdd28b67f386f91fc522ae76d86f91da91ede74086f91cf51cae05a872b11563ee47d8843708ba116c76b8e7d1fea1bd47fb85930f6e14048c18f2101361e643c8884711161f7c3d78457086e10cc07090b9025e05e419d8359057a0a744eac26f0032031a3dbc6e9086e10cc29c85330296059c254809b0f6e3c82455cfb10dd210dc21984fb0b0e14e4299814b02ce12a44558e7913aa3c7a455c4fb1f62115c21b845d11563b6c7138ea10dea026c76e879111ca222c0bc8fac91573ec421b843311561bd47408f2513ab026c3dbc02d01c21e443ca888b10fa1ebc3d487b69157115c0c8914709f614fc21b843313aa457c04d80270f221e54445887d0f5e1ea48ae8f2701c21ede097835f01f91cae3db8fb908ae117439588ab22de3b6a455c45d1d8a02d437a844108ae06444ea815911551cae7e0845d0b0e44a422080b50dd2115c37a872b1dba2394397819b031a158485885368e5702d437a8587225214fc2208fb10dd2115c0c880cf0ac6457c4ea8027115602640a583710f3214dc423849d0fbe0af414e872b018d27564728e8291573ec421b809b0f36202441784570b0e11040c88567016a1bd437482ad018e00648ae8d97090a44ac0b3901f04dd218685985608f6f3ee422d8fbc8bb306248a240b5816a3e7a24bc505089102d62ec849701691a4e2be8cc08ba7112c2c88494892f09c4139827b1f623f9c7b580d910c102d63db843311563fe47628463224602d489c916d1fd502d67fc88ab089a03643db8ec508c6448c22b858b0cb2195c38f88c5144a29ec8b184491ed200cc05584b50b8a29a45408497145a02d45d9819909ce275224bc6930552098c3228641148a2a2454182c507821b6435785990e5a226c44e8893110a21dc42b86670ba6125c2f78a71142a156c57c82589ed3096c50a91771c1208cc7b45177847a08d46ed516d82ba45da891c46301b2113422b81710156005422484fb1f793fe62ec8fb89c0f08f40324dc5867609b25d5c50702892d960ed826e91cb163489148b1867609aa455c7b70bb2115c21b843522da23945b28dc508c63fe48c088ab0cb21c7c70188c5149a1124458858b1c0d22c62318457092a) (ReplayFast.packedGroup 6 0xf48c8504788e6411a8c8c12100c1463e2b7851aa31b01440114dc58de618b23bec0e109ea02443be829d01721e7c3d8800d22ca07346e2477d84d209ac0e6833b0efa1ecc097518b805608cc03251898f3e1ec48c3c0e10255461623b916890af11cc42b5181806e46028c1d0f50105460614480a88b6b075c2da507ba0f60faa8bec3eb0ff220328bcc64d0aca173425f8410a2ef074c01151738ffe227a8b8c5e30b4545be28388788ccf420c333516d82b6026a8b2c4f522bf0384097515d804e025a8acc4f71115454601e80b6a29f09f489a514384fa42f22eec46f082d16d62da85dd0b4544fe01e8062a27700f405c513988e2015c87c512b88e2015c06345e18bc208a2881c79f21bf3ff485ec02d0131416e04c8001017141660249051898610320e8c1d10fd9406e0be8873000e02da809c58709f611cc2b348e58bbe1062451c0490819228623880570181226602884052245224e23b89d4912311dc88144bd8c8612f222bc67308ad223624e901a911700b485b488588b2414243ec45908fd21ee13e915090f311cc472487788e6450a439c093217921c635890de90bf1aa425c484988ce416240ac4eb20b51ca635890128baf1ac42eb45db8d62176a2eac6b10ba91b1635686c48d5f1abc394472d8d5e1cb2393c6af0e4d104620084108263024c098412f812604ba096c0930259103e200840e8257024c09540bb812202ea16cc2c305b102de04880b6881b10042064097811e025a04dc08f01350276047809c901311cc8ae47ff902a1ffa3e9c8150fa51fce44287f28f8722143e148079012201a3e7c8090f9d1eb640487ac8f4b20243d2449b911a126a21dc88d08750036446800c8f8f22343e347bb90921eea0e8c87303a1213e439884e909b224c43b484791262242421c89310991fe644987f88f7b22643de4835908e228a402c847100920ce43888a0906321c441a477d90fa1df2411c87d10bd206e43e881a8fe3222c3f847ef91161fba3bcc88b0ef1208644588428ccf21ec33347f390f2199a24dc83309351fc6418849a8877208c21d47ef904210ea177c7f305dd1fb63f882ee8f871fbc177477b8fda0bba0e8c7c303a100363bd800c8efb1df400647798ef2003281dc461012240ea862c6b521891b4e3b986d2a14f1ae485350ab8d7242aa86dc4a321b5428e19a90a2a0ff17fc83f507d8d7241f284ec76321392fde35a8bf6a0af1ad482b505d8d6a4172579c6b515e51076202841c882b101420a5015880a4052253c407094d1b4635a86d08d9b1ad436646cb8d6a1b2a076c2d101d91b3e35a86ce85cb0b2c17245e98d7217a265dc6951975106e202841a882f101420b45a38812168a80bc6bb202d133e35d84ce89af1aec26b44d18d76134226ac6bb09a90abe23b82ae915711ac45550a18eca4282834c28b20e1185630a9068998f1ab4663484590e2211285bc08f029a038485b809ca24f0074132814690cb02643c9c793111a2192892c46f0891400e27f9002a24700d4893510f88ee451a87fc43d088a14d2877c47509f6161c87750f5809a43d2828c08f20a142e606a90b8a1eb013c18650d188a244ea3eac2ef0fde22143ea82a2a17711cc27d85870ac5407e014901ea17311440b890b3806602aa828c02720a11e3e404878ea0a3025c3cdc79b101220bc23f503f82ce1c8a80fc12100c502362bc84808117022c007808ca01f1be428e500d808643ea804c2ef0cce40fc3f6421384a20c32105c2130026082a157c055055e030a801c4fd0d0536567f58d9484ab09541865001943a139c4e747f585de20543fa47b1911a1ec27b5c28922b520f67b5883c9fff1e1c7fec88d0f253fb6056801307bd3fae20384489fcf00a48214fb1804e3fe27b8cfa30de63eaa799c26f1dcb0b3480f4ea392f626143a089809c7b43742b04e1589f614d2707ce0f1d1e055c71e4e0f82a6057c7994e058dc21cda6d0c6f90c593676013823d0132365e82882c09817009c87f4c099812300c3a08c0a998315f42588cc09a370bcc09348658f0e018a3efc6bb00a613521a7c2cd07a60d3a3d7c2ad2039134e21a84330df23ff222bc6790bd2193221bca4f14921d0452543e3859a0d3a1efc2ad04d1041635d84d2816b02d485980b508c2117c22c81051dc23b941ef81891d46053c22c846108be3b840c48ea302f209ec21a83e31dbe1be485d43e388b2118422f8ee107c60624751817904f610d4228817117661ba485d43e383123a8c0bc827b086a38a4432862d0dea3b9c3978d1b08ae10dc219809b0f321e44423888b0fbe1ebc096833b06b238121efc0b508c21164082845f1dc2115c1ef81591c52215c0ae8ede87bf02d42308459020a3b9413d845f1dc2115c21a843307be38a442b83e31dbd362e1f2837c99cf0a24433c1d504d9215e8ae915887bf09ec21b843507be444476f43df88ae10dc21a915d07be3b9a082c0b508be116422b810510ce215c0c881851e56365c0ab8ffe90cf041406580b508be116422b8437086a10cc42b8179032206148048f2b1b2e362c7ff86f9227d215e8b981048fc3221442b43e38df245e2082c0b508be11640828179032206147958d8b1d0e054c21b843321e9041605a845f08b2115c8a381050f520f8c0ac8dba8f5305640ae8e8487c70f8c3d481591d0d1ea6433845709f6))) (q (q (ReplayFast.packedGroup 6 0x43cc78d8efd1e1209ec85e82c11c6a08f411a8fb72172372a761c1c50a0213fc94184fb1fae3c647718ec302fa053c7d0857525e72e8c978c0ef15593b0e0a78ec29dc74bbc0be8ee31d8615d45a48b5706be2e22977cb13161e13ac5454f2b9dfa03847954de3847a08d46f14e4584fa09dc13d8e44a4831a2c92047818f02225a976cb2109d62a32965cb9118ca2c160778b049fcb1fdc4474abd89d62af272ace311c46038472a4f1fa596395a769cf1f1cf23f949038ed2a5d711fc21a845b0c5616ac75852e9888202c4973c01304d94b960a9809aa5c34b8415e8ebb1f3a481c73052e18fb643cc7fe882d25c24b8e22e847ea5c342f471552df807a49e296ec14f16454b6e577853709fa12e296bd2d71e354b6675a8efd01c23954965c14d1e55395672f92cb1ca94b5e7d48fd925963b3a795cf87258a3ad26e6c50109f6496c6e68f2b1f41496e7918f2d24e63a92795cdcd1e563c7c77a84c305ae31726e6cd291dfe3bbc9328dcc9a530af405a90f324b5349e5b38baf025231b2692cd291a4e349496ac4c325a715d464d52d18b5634ca967c0e125894b3658a8b0906be2c2a803cfa11dc6401c07092cb829e4b12964c2bd24aa40ea963d03520754b169018cbda05e21ca65cc26f16ca0b3c8014aef8eda071240acaef102a32e427084dd197d32e665e84e719892056274881509c632e26c6d03b1b1a47e469252c3a1ea0222960c5eb085a097464f8c9d0be62f9295fc79101314af617d83d716ca400a95dc4ff0a02111415692bb233a1c2c137801322794aee0e2928313a94ad625892b490df21bc24052b982f2158a95bc15509ea04aa95ac15b252e413c28d52b389e6116c21d453d8092103a29bc537088214f2958c57b08f94abe261856f19714ab62358494a55700440555107a20e0272954c5070312158a8cfc4f5233d4a9e148826ca54b12c48c74807900e2102951c18501814a860c288aaa53f11041a3929d828e4a6e00e826ca533209c7fe9297805a056c04b529580861032949c347028d380e23b8e02a523085c2f78244a51f0824106860d10e92bce30e8af28dbb1b74224528d8c1e1702945c5ed0e514a26007801904214a1e158818f0189487e211921ea50b11440b88534a05b00bc2d5902c8eb71b6c3ad8718a5070f241f1528180ae11c4061527f8daa1c9a93ec73f24f70eec1f54cb18cd619bc2a884d106061cda655c3b907d532a6334867709712fb61d190d6869f04cc1a74beb99522fb45f585ed17d132a665585f30be232a2655ccb10bde32aa93cc45d08fe1e9405c52778db61cda5fdc4f317f5491627d9244a4eb00bc14180988f9316ac3e4527390fa1e9481d5271a4be21f2935c16324d549be3e887e6a1e3059c28085348b0b161487850ed9b3243b2936d26108f949ae0c481c2a1e311cc8785197a32e1e1291dc02d029a038404b87910f2a205c6c9840d2476138407c526988ea064406052679ffa499c413847ca4cf010c3c88795102e1e2420684e100c520be8cb88248f4b1e94417486f8fde20923e7c7cf10dd4996015921d24c721f4930c78f105d497e40d8828a4bb431c315525b905a11fa816c62b205a026292cc02724af21f48658098a36706448d95255a06a1f62929c46d0831494600b8088a48f1a9c923524f8dbe0f8a8e1c4532385493600c8268a4971fd444452498092118405b524784060b8a892c4050a024492922c4730891490e1488268a4830c5c362523f906220723c5c0f90f561e2c031523d8d7a0ce291dc4d908191ece40d87b2a473130c2a45237822e135212ac24d04a948d622792228f5b1eb442051e783aa479a919c13b04dd48c62518104a45f11dc224522d853a030a915c4fb0a6548a60fb8022a44f014c02a830ca44b00641075223880a4492910c05b0619487e02888e4a06f02dc81b8096a43b08ec82148e588de239290dc5730a31484e2299212a43309a400980b0a42f00cc06a80aaa42b114c14b80370161484e14880b0a423364c3d9520f84ea0262906c6310c3d482e0aa812ea413076c2d151f38d3a47ca903c17d1115468e01a91a2a40b1a74172520388c605f405d5201832211d48a351ff819e11dc15790e1228d47f6067804b21f311dc87c51fb8b2614e28fcc0e1029a21ca8fbc1db0b8d47d6156826ea38f118c8e351f386561b3a8f8c25b141547be00e820ca39309d411991c9201947b619582e4a3d740d48d5903aa3d342bc81d51dd84ea08cc8ee51e7851608328f2c4ff0a020f8a8f1c2750466478689a8fff21f5477e00487c8a3bb44d48edc7950f12361a8ecc185018d475e80190e2a3ab00f43c945098a121a0a8e9c2ad20d1474642a88430b5d3fae388870320063fac34151cfa3923ec28e6c179230f05348c351cb80861e4e013815b02421e4c04b51c99ffe44d28e3c17d016d4716229803301aa470e14880aca2ab11dc8aa51c18986294a8dfd037207546f67fe809ca37708cc80651b98186066c06347ed90b21fb28dbc0c100a60c328dac49d09a146ce23a8566a3630c9c17251af89ea04ba819c125206546b6266811aa31f13cc8c751ab853a41a28d4c3d107c5469e2a488451039469640b8784a347094c04151a180a202128cfc0e102a204aa8cec6e5069d466e1869199822204540115197a06a02da8cac6f30c5d464e119802b2323) (ReplayFast.packedGroup 6 0x1b2102d2d701c23c6a036c6bd1b6201cc0b881731c8a09b414d806d040a09c4155829d088a111c28084ff017a149c0a584fd19ea06cc06e90fd1b9634147718e5105ee03b4011803b1c6e349472c80e11c41396693c8e6c9c6f026c3c890350a0213ec96c8e37016a02e2728c50109f613c422390f500464b6406f8d251c6e02d404d87911ffa40d4413903b08fe3b4a71bc09b016a3ff4413847f1d8d349628084fb1c4a34949628e3924e638da692ce8724e639f2682c4fd0a0213ec2da86132006133c6928d05005a396267ac655088a140427f807302e605c405e86bd1c8a09b46d8829b00da081480a81c903f60aac15484fd09f60fec22384450b821a042cf910d0ee6460c67a8059083a3636089802299eb10ac2678ae48c13296450585f114b501b635e8db100e605c40b98e4504da0a6c13885271ba6111428084ff017a01b4728820f001e0094980829d02e2149c0a5850109f6400c30490fd0c820f7467a809d0f321e4487990352062363415e8d0c9b1b13ec2808cf505fe13f42228d8d09a21072304c2f109fa140427d86d105fe134473485df0c1219646928e591a0939a6222841d1cb233d667a8d059a0a4b3c6794e59813a1e4481a90311b1a344a728c2a92602400c178865504b901b635e8db100e605c40b98e4504da0a6c2938dd31b9601b47044e45859e076c8014e0983aa00d41074dd3a11a0b9419590fc9b9700d427e8501088e11140288899221203b40898ec3200501b6222850109fe01cc0b98171017a00d435e81d504da40542928db1260213f427d844720060bfc88484d700da07243b988149b63218465c46bd8a0213fc03981730a4e3b941f192830eee0bcc2fac6550da102f615691b9001e006402b804b00aa09a41378ee507c6193417986510caa41f414d85e904ba083c33682e480e701cc05e8651257502f603983ad09fa140422383f90e1e0a1c14681cb038a14dc06980cf017a05e40c585f50d520eac076803904ca008a2fac70f051a0a1c14782ad10c209c465c82cd0676099480185f5088a13f427d84d10d7a1954217875d15c92b9e2178e131c3a4b5470446bd8bc610722fac2ad09fa140427d84f1088e11143bb864d0caa1af42e685e30be9218e01380991ffa209c7df887d1f9117d626b80ed004600942fa88630f0e2b9c7408dbd1937010c80f4ae7a16e3cbc6e992591e49222e3da87970139218e7fe87b10132391471f45f5885e096c64d8db10bea21744318ffd0f1e0264573823d20862fc45f38be50a8239f22fac5f50bf216ac11e8e4311163bba6d8cdb110ba17d42d58db31116372a6d8cffd0f6202646d88e4581c204c264dcaef0132326c7fe882711164bdc7964c9b91163cea577c42f1d2a39fc26192d31d112b9e7308db51c86396c9328e5890c3111435c86b70c990eb615684fd0a021114134826b00320b3c0ed80c3203a069c8ce870f076214dc354900320ea1ad43bb40738a0213ec57790d310c201cc573919d07f21c3c1d883ad0a6e07f4574c6a905cd2b9e039886109f6140457790d304da07540ec865504b101d603a81111c8a045614282831e8104460888f7f04fe3d32088c27904ea3d5203ace551c8a39a41398e5080e7218427d850115de434c220807300ea4054384853715d21944354869b075643f4385826f0caa3edc8224073a1a6111c8ce83d307060994143819703960c1c08a811104ae01cc011486195de140427d844715ce218464d83d304ca46640cb4c9b90c22b9c57790150e12326c29b50158a0213ec22392bd032e0c2c08a8111197209840114c9b95de2b9c430852315d2140427d84450d52326c34d83ab14e219443bb87310cb2195431f81970536045c85c901526092ba628084fb0882111c0d383f907ea02ac0cb81150222008c0ea8651053521865738aef0a0213ec22283ad233a09b41358019059e076c15581970616045c80187090a6e1a6c320901521fa069c32c808308522b921d6c50109f6111c1fc870f07620eb429b82cb0d520f4c0cb830b022a0444430900295cf13ec2808aef21a6004c03a826d233a0fe438783b1039614dc35492f905ce00d432c80dc80eb4c1c57784fb0a02004c5748197022e2b9c1fc870f039614dc32c84fd01ba01d425c869b15c92b9e57784fb0a02004c5748197022e2b9a983caef09f614040098ae9032e045c1468ae6a60b10ac57253038caa171264dc7090d4a14da574c3d707a609ba573c6550cb219440098aef0a0213ec222919d25fe09bc0e582ab0c821dcc0cb9015084e2b965728c9b15ce137c5744c9b89c613846514ae599362b942758c9ea603190490452ff813e0a6c01a80dca57b0c1495e52fd856e085481e52fb88ba02ea97cc4411f6e027c173826d0762467296dc5ab17d13b8e17886d09d87178c80a4d278bd611042228fb72172096421884170bd22faa577c1c507f22bbc29b92db0d361aa432886590caa07141ee8ec31dc6140427f928309f6349c7d0814f259a3c7e7e3817d1d8d349e77180e10a0213ec22092f5104e20b47fe90f31a4e3e1c7d28fd904f64b941608e71047a42e46fd4d27a5ea209481a882d21e615d46938431242e1c2c14e920325ae3c7c75f827b05794bd697a92f78aea120e22d8482a5eb4b8c7654ee38a0213ec78b85011e261404220857508b6120c413882d1ffa)) (q (ReplayFast.packedGroup 6 0xa6c1d683f51c8a0c2c17c8305032e195403a870d0b8a01dc384870f0a4e01cc03684ff0a020a6c1d6876d038e0fd40ec8e4504b221846bd8659146e01f406e43f59cfe09a2151c6b317e62eb410a8319056e041c66c903c847f085411f823d07de0a8c12fc25f10210c0e6428c830be62f6a132cc39187e136c61d4077a17201d4387806d09fe140403b83e30606346a03bc0750e1236c4320806d00ea1c2429384411f6e1c3485c806f00ee400c9819208817b042c0cb407786160be40934075888201d4718852500da02f40dc80ab001e13ec835844500e6140427f88631f6e2ba403b8d25002609bc320841d21720a740d1916907ba4ba4148865904e210a432a8bad1b9a27940948a3a817b110403680731c62149403a8fb70a0213fc4318ae900ee349497482910cb242e427d906b00de111439c877721fa195435b87310c7e09bc5b2825b0b8a331c00c801303b2349c20e910501560c3421881a102022eb47eb8baf098630ec6358be518fe3174162831325f901de1fc8c9c80eb218c718806f00e601b403a83f90eee43f432886550d6e1cc431f80bd00ee400c722920904d20a1c2e240778a4a13f428084470d520ec4143826507ea048c81990f501da08a403b802287eb00e47598126817b14941d586a91b6101d632880730a0213fc6928e310e1601d43548dd280eb1954039850109fe3494385864100da02f40dc865903460fd41ee8e3110c601bc38582a900ea32a481940758e160aa483284310c12111427d906b0862105427e850109e212e4352870b053a275492d900725c209c472c807490c738c4292807300da13f427f850109f6111417c832f0666049419490170eee43f432886590caa18fc21884151d7a19b48338beb1762218c692870a90c713ec5778ae7076209c44314bb180da0ca41978e310a4a2ec464ec28d07612ec62208e310a4a3edc27d806d00e60cbc32a81250cb210c422284fd202e1ddc31f84150666194417c90fd1d7a19b48338beb065213fc2808d2504de004c055913d03423f5c5d68baf098630ec64e8be518fe317496982b703c63d1a5d7ced902fa3c8a5d6cbaf1762137c5d64ebd89fa12e408a8cb89c6314dc0b88e30997314042228cb91d733b943264eb3888e3a060868109004539fe155829b07c609b272ad1a904d938c608a807300da13fc28085371a4a06bc05ed0fd0ca21c2a037c671059a0b3c136868100de1954088406f8ce20b34167826d05e20bfc16582d100da194409384fd00de02f2704c45d017133d601e90d5017128de3208bea817b42e405e829a8d8f49e466a45f5805634ca102c2a905560c3208ac1730e1e14da088c5c10516171a05ec1730e1e12e429b407380e601b419b85f480e701b419b84fd09fe140427d84450e121a6c363869d0d3214dc328814b02e606b40b88659017a13c408a8205024603b40378cf500e609f4088487385520aac81946c9803243d4155826880df39f40378e08840b049c18183e30e160a741028e5904e201cc67a4205886201d414d8a1a80e721cc04d8ffd104e4bd2036c65900da19b4222850109fe01cc0b98171017a149c27e8651146e39fc102827d0d921c2c77283e3069e349432683030602037436385e901da014473e8e308d9301cc0a58e7f146e081413e809b0f3243cc328806d088a140427f817302e202f429384fb053a0aa415583e31caa075413686c921fa0f7415e46c984fa026c7fe88270f3243cc33886690d8e1b2434e8699061a21cc15e82bb07ba08ac5388e09001e4bfc21881c9022e105c05a847e9cab01cc0b9850109fe39fc51b820504fa1944036844502e202f4293852505363a043638e549d0343f40d99001143d273e50e89cf09d2288a102c501088a13fc039817302e202f43288e81053a13ec1024e819cfe1944036866d088a140427f807302e605c405e852709fa1c2c77283e3069e349432683030602037436385e901da22640888e549cff111428084ff00e605cc0b880bd029613ec67a4e7d888e448a734c82508fd33d67368cf50aea39c267ace2508ba12044128e350f6a39c251bc65100da111428084ff00e605cc0b880bd029613ec2788a3719ea1b1c364869d0229397e2d58e729cab052c28084fb1c62026c3c88e379d9e3f643da8f1a9c63052c28084fb01361e647fe8569104e21cc97192eb1d9921ce763809b0f223c4c7e387b5a06240d4231901a822b04547d08e5b1d6e3e4c7808f97005a05f414290b6822b38dc22e81151cbe38c4070887308fe1ed441541159caa09c472c8115022139660ea90710422082c154803504b9395622e8e518f36026a71bce231d663ae475e8285005a388622d8dcb8f36026267ac651088a140427f807302e605c405e8527029613ec692870b053a3caa51bc65100da111428084ff00e605cc0b880bd0a4e052c27d86991a4a1c2c14e8e55146e3e8475b8f931e023e5c1428cf4946f13ec280844509fe01cc0b98171017a149c03686990ca23494385829d1caa43f40d986a70b4a052c2788645005a025c7fe88270f2240c43cc856925c63acc74e8eb91d7a0a140709187025e116c317835f0902151451b4d259dca4a0c3bb4d059f0e05f475a46bd846a0b5c0f7434f869e4a0c0e4406d80e6149435e865100d933d690192c50f3e000c8de46bd8d761ad440a406d8cb2) (q (ReplayFast.packedGroup 6 0x195c7ee823d06163ea413c82c107ca4bfa185ca2d053a195c7ee92c50896095c73a805f1f1635fc97a8f610616096c13a92fd26021c5438792e11d9e441495d8e451b620e4413451059f1608f40138fc1257e118440b8be7220a01dc45185431fb14c0697a92fd1f16095c73a91f11ec24b5c32b805f04b60c2c7ee823d17ce2fbc3a592ff8cb23f8297ec65700be096c1858f8b1fba08f42498a0aa5eb28b414e8e7e945b3e2c32b8fdd047a47c412b8e75057609c413a8f61145a456c7674a2d84ae39d47c591f10cae3f7411e82bb04ea3d840ea8271258a112c6be8d7f08d209b461d83491e3605cc97a8fd909f649145d98a2d080e4be638a8682a5eb3e2c11e802708c64bae0be8076a55b13ec23392aca1ef14040b690f6a5c311ac962830b25b3034c2e952d7846609d416052d59dca1592962cfd304ae39d47c592970f2a1e249628d891fb94b4e3ca92cf8f123622962c2571cea4a5c7fe88270cae19547e592c1a2963f8295ec057004547c68f887db1ffa3e2c12b8e75004e026404b827104f23ea40a68c3b1e354aee202866108964ae6232844884a30b6c1288208a55b160c2b3526d82b2027292dc02722760a748388271050e0274929c1591f5147c63ed8ffd1f16095c73a8027241e3d828c1c0d3255945a614e8fb484af45a478d816304ae03648cb80371f163d84119830b00be195c8f8425784ae3b3c01e8fcb08ba494c05c829d1f6a460c7b0525384ae3b3c9298fca9eab3d54137525388ba496a8b4c2571d9e494c7e5845d22d2496e81a8e68a2d3095c76792531f9611747c58029007a02e414e8fb522d23d82929c2571d9e113406c925307ea3f64234858b092a458c1855253807a48963d092218f12407a1fac46307e948760158f3aa37b495415d40af81b20a3405749d1806e27428d4c28d0161465e22680d9015543ee01b82930159274614980b084af3dac12b437d87ca0df212bc30b01963e2c7b0823300be04844e8825714153cbe0218f2e84af0ccc093830704ad2f962c5849486173d840158f8b046643ec1858fcb178a39d48c18ecf019615d47ec8be524d23f0401d8f2f9e5e21f28c1cf8b005645a61198f3aa20b13ec239924518ae10147e04bc59f163f2c015823320aa3b8c9078f3b053a3f047fe8ecf08e2015c41380c708fe116c0c88fd88617017c3048f6109220c2c73a8f8b005608cc90790550f2a0a743c48065007600f48148ece8f1b3f4c8cf8f1a8617048424884871f164414119878d06163f4c25a84b117891e3624884871f1644141198f8b00d21e3487982c10cb20a347f083e51f5143ee02f860921f63d82891c32905c144161388273015e05bc7d450fb80563e2c11990fb09223f2c242882710523ff43c48065007a3b3c90780cb1ce943ee0158f8b046628342468fcb090a20a43c48065007a010c76791391f8143560679138a16f40fc7e9814302c64a5c73a504580a2021a821c33b19cd3b6e76d851ca07b183c2e2501b8d3a435a031d19700c540563a28c849fdf003c7f7500780564872800ca13141a2824365874b0d2e28527cbc46508423dfe028841881ef143c7f08fdd024a432425a815b0afa1b042588cbf03622dd2033c0671b7203da7aac6e30c993d3694c847e9e8305e408e856d03913cee22e803d08fe3cbe93080649e5b11fc93090fa9dc721f4930900c9da700cc815437d8dee0df241dc44d1f9613d4070857b0962146c41b883b2062364c097833b06b6339c07e80311ec13b0e073818302853af61468eb382de02a273fc28720e1239602b88e49cb31474718d04f0135374e2df85b70d05373606381a90185120e2b88482830311fc0c084849a4f0b141df87f49a4b0ca409345d78b32175a68dc39d0e3d336683181b52429331e1a3826a98af118462b4cb98516219a64ec44f248a31fe702844898d7114c14c80ae98bb010c26191a70819315e40b90350092228c05b84bf257130ee0ea834704d930e6021840e982f09f404c4c15822e1342606c0d922c52fce226842101ae12525f2c19111412ec622690b2975f01649104bad805a025c5b0d0cb10f92d0e0d0856295df054c3da4ae78f4a120254aca7105352756415847c8a4f149c4ea80f115292b8e8668096958f00f4936901e952b03bc62b4a37807a407a4eaca95158e03d457149cd80ae11c420b488b821e0412432c03d08ba218e936806290c300f4292481193de13944f54731881e497c23f4709a44a020a304c61b04b5179623088a28bc727344ef80f313cd149e54a8b4301e62d82291c45d08f90fd60be9150876705641d6c27f01390c2e2288171015d0c0e38b87150b810a8e29586a10e3109967558ecf0b563b3211fc45102ea02c2086c10524a6134205ec1d3088e00d4027802280ef00f48cb806480eb0384016888b025d01ce0398c1d18260d4c60b407380e630541af8c0e80e70d641b58c0c80df3e7c13d8f8080db195432c80750eda01b403a870f0e1202f418580770a4e148c0378073023a13f427f850109f6111439c81c707ea037415683ad13aa218465c80c704e20f8c80185e50b3e178c01d810d05e60ecc83284d708560994304830325822fcc11f82a28c132bbc5738525804e219205ec50109f6467495e8db1055a02f21fac12300d603b473e430b80ea1c3c38480770a4e1c3427f850109f6) (ReplayFast.packedGroup 6 0x207c3c7901ea5c31004279845f0fdd4b1627d858708e6315a90ec04320a146760218791102e41424eac51b08b641344ea5173a4c2361a876c57b252e056c25890ec9cab08ec90e413f827e46725f2ce5504d11b662338be48a5314a425a43c187821b6419e91730e4d421e90790872481459e8cb846b22cd45de202805b22ed414622f90508c97192c22448138daa204c93e52c18dae1bfa95fc14d02a23a4295dc6a921ad496e1b786290df9495634485f324a70c843624af38d362bca91cc31d0d0e0d6436b83eb1027204c37e52338c322fe2907c68b05b144de19282e38d460b8a882c7690662410273ec1731cf9435634b86caa16f1cfc357c6d50d5d426e37f8847110140063d292029da70f6493b4e7d8e1e14e2535c3270d4e07fc1734a538d3a0cac3684a2b86561a7417149d38b2214d2451c405080e222a43cc8bd00451d7e198875f21351e360c281631ea202ac00b843d0181103614e826a84af035c76940f7869611a41a582571bfe036c7c58d7d1afe10347ec858b0cae196443c829d0c8a1e342e984951fa6110422685610ace39d408b819301ee022c115821d20aa0c3489b8f608f1b21e4322829d0696095c6ff840d1fb24804767858b08423f04230903b0f3e1e843d8881b114612fc2b0884909f6141c0bc878c90f30d2c32c8fe10cae3f742068fd90b16095c6ff80db1f16274c22084fb092a3f4c43c86c10afa28ac53c8a0d056e1b4c52449d3869619647f086571fba095c6ff840d1fb24804767858b01b6294c21084871f82118402486c114d6158c2b08179016e1e8440d88a3081e274c5fb88c321b9274e7ee8fe106961b0424389d30da61b2c57f90570d361a5c80085330bde3f4c2588a6493a729e427089d294d70d2c32b8fdd0cb23f8412b8dff0d82108424384490036101c00a88c311162bfc0414a538696196432b82571bfe10347ec858b01b6174c24a8fd3089a39d407b808b10f33f847ee8bf90d8215f453c48458d36172a206c34b04ae37fc06d840d0ba63f4c2b7853f108a35fc12b8dff00a2105c86d8419080a0d2c32b86590bce3f747f086c110f229e42448449094239f4268901705ee096404548ab94b621e65fb8bf9011521161a582571bfe036c206853f1f82130c32b86591fba3f843608a5314b6135417b90c8881b14fc1a582571bfe036c210848d1f82117c261884520b21034767803b0182062c32c84d51fc215dc5364845869621142bb92fe908b207442288191ffa095c6ff834b08423f04261845f091a14fc06d8d7f14da21e486d84d5099e3c6c08b84a1216d21e61a582571bfe13dc2a4817902fa22ac767422184420962364caff17ee020a1a5cfcb10f20d2c73a8f8b0d9229ac767847f104e20947fe90350616026c82d8f61053a41c4143925286973f2c43c834b04ae42e46ff4e03a4aa0af2535c2571bfe380c3648a6a9c6f44c415e4a6b84ae37fc23b9201228e3f640bc818522b23c6a43cc2571bfe117422c8ecf21aa3f021a5cfcb1fa60d2c7a68e7486973f4c12b8dff1afa35fc01980d5069621e47f0866114d63b3c02591ff024a2242535cfcb04ae37fc90f8fc10afe12044128817105a20d406a80331f164164882853d1fb20a742e684731d7a19347d4872513af0f9437b875090f33f2c95888270f6220e44128f1b09ea15ec43c814b1ed121e678d82571bfe485c43c8179233d21e6220843d1e36095c6ff80d50066451c43c8e3702ae48e21a5cfd304ae37fc06a80331f9635fc0b19217087a11049078ecf2466050c00b89d724b6209440b834b1fb241647e084b521b612c420e8a610c7e151c535434b82c6095c6ff92170882050c075801d002e05149078ecf1d8610f406a80331afa35fc8b78661243e4414448829d111615ac1a5863f04aa08a4819525b890612047ec857f22de3f824ebc16313ae057491ccebd1f5148ce12b8dff241e3b3c0b19217088210fc06a803301523f2c0bc81891fb2120c4129035017602dc14e803b224e48cc011520f830a455241dc4f324711b2612b8dff1f161b24767883b1c0739d4439c2ad1c0520ee138827522b63d82364c27104ae37fc7c586c9053a41c47b0827504e639d48f88fa88d931b2441d8e748d9309c412b8dff1f1609d413c8f611f52075461d826d1e360cec4398fd30d9243f601a82db049e0822439cfcb08ba095c6ff84f502aa49cc7e092b11132209c06f87b1025d20ee13882571bfe00cc85c80d523e23f4c05680a91f52052c0b1883b1e351b2612b8dff1afe35f436481d504d200d443990fd04a60224307820ca1fb05cc330870f0b260fe41d890fd0d3a1b428f8c03301aa3aca882cfcb08ba095c6ff921f0caa3f047f08ae7a07615fc5734e4585760c6415e4bc59f5209e473a4a2d82ea2742448c0850c36020a185c02f241d095e7c582571cea009c1858fcb11223f0443e8ee3104e08cc5168ffd1ec23914767489184ae39d41858fcb004e28b47678bc51ec239147fe88271122195496048918616017c21888909c8b02646d8c27122b522467c58fdd047a0c2c3308a2d1d9e015c23782571cea4b140478419082e190444880c702f2062c0c2819103523c6c7ec84f71816054c7d491b5022928b61858fcb08ba095c73a8bc508fe3d8441388251ffa40d492d471588ba00f411e8f2c861747c47c582571cea))))) (q (q (q (ReplayFast.packedGroup 6 0x34cc85e87950f1202546b98ce100724af46b0900d046635026b9c04b2402033c9f18d731a4245640bc910ea83708ec11a8cdaa81b0a54a06541982de31aaa0bc23320a94af616782d1080a4af2a0ac44f2489504e16682d102c60502a08d3f92075503e1668cb8a81b0b34165871702e60eba9f1c2cd05a24f8aa05d0df104d216616c887110b21f9a82dc827104a3ff481a905a9b1f49e400093aa9a6f363c11a8d369c6f38dc23f540984e24faaa03c28f27d550169f89278a80700cc3408671059e0b2c14982110412094c2e05401859a339a9ffc02927fb08f47974a39859a0b2c518ca3114720d7c52653fb859a0b3c8fa53f9853a4c12953c2cf059a4a9a9fbc4390a3d4fd60138dcaa7e700cc8c653f1853a09ba9f7c1030fa94fb611d8d86a31b0b3c168840523194cfe0b6933ea443488441453eb859e0b3413650e78532439a99fc501267d4fa611d8068a7cf00bc92b537986524de262ec4f318b90ba635182e8a7cb056c8b6904fa09e4a929f1c185018211140a443ad82a600bc1d6482b9056120a9d6c92b03c624ca6cac67b0e35208e01680311c8d1f2e2fb882310511eae3d587ca8e23053478647038e061c446ca52f980f24eb2383c70725f14f86222843d21fe455c29c46938dee1a4a085c10b024d4f7e0e68778a61301442109308a7bb05543da4b4586d62d129dac4670b064ed2882d0c5220a072a9edc6f717f5499e22c9266a7b307641374e158b0638529ebc5030ad54f5633b84b2a7a7132c2b153d189b217929e7c29d01754f3682086cf0d3614ea9cbc2cb272d4896912913aa7971c9421b87430e8a29e2794c15f02a63ca29e4c875041d4f1e00c801301094f1635390d6a787413428f441b80a2106a9e0c67b0e314efe1c6826c99db33b4675830ca77b2ebc266841ca77716442258538a77305647d54063807a018a28cc4f30a314ede21c8518a76b13ec62b51138dea444a9d9c73b19094ec689a8fff227d4ebe21a862ca75b442481953ab88ba372a9d4c18902ca0d1c5d5410b8396042c0e34a1786d6285a9d3cb650d054e9640b9058a74714240a453a1887a158a40dc7a110364162822c423208948ae225858324553eb602b847703223eb49c9539f82b61bcc883539d8d3e17229cdc1730a6d4e66156924ca72f0c94186479b8f3642f2982c2cd059e09ba81cc03520713ace01b8eb28f1b4c143c640f98242054407c53958b0e13ec43b4fad8b0e13ec7d65043a08645929c9c4750322031a982c00f0022032c0c2816326094e4697b938fa4be4142705ce0b08f54e36819825501053ace1498eb2a7171aec35b8564a71309ec37c862ea70f003c87c538581964e0e156933481170954819808aa70306444044eb9855a075475c915aa6ff09bc134829b07060e3c0e5537d8986265a9bdc6a705c94de695d82e50d4614da9bbc04b019e47fc99dc035024a4cea9bac21d04b14dce705862ea6e30f2c1fe536f898626229b6c4cf13113ae61438eb904dd4dae25f9294a6d3179c20e5367886210622d1c1d70b454d962ef841ca22b00dc1449114a6c71ccc37353618c9210729afc5ef23a316648e885d4a6bb49549adc859110d1ede23b86b70d721eda9acc7250c99453600e80df22994d5e1cf820ea10f0dac84340e781ce008a9aac2cb059e083a9a9c1f9064e0e7c170513188fe44c415d534785960b3c33886810b82083a974c24f04920c3294fc28722b5486623893469b4309ec6d0514da29a04c20bac45102ea0a3490c517b83b21782125c01304dd084e125821282d30a341a38169253e4ba48bd80b0a6a314040a2512588a244929a7c04b00ae10b2914c207245147be00891eea69b0b2c1678210a69713d40aa851ca693101421588b6a68f1ae435d805708394d160c28144a6871ae420e5341884e021a99fc2d1059a051a046c45b01194cf60ea8be4a677093c041450b8d4a12e2284c50b0a114ce60a68096a653113c9945337888218f299ac47503220312999c01500420822998c2db04154c4e21e863ca5cb19ac33c85c6a36f43848db52e1889e1c5c0b98bb2a4b74b8441248138e7e204a35ec0310d7948e6346925aa0b7117482d52078e9248e262ec45f18b9444627b920680eb053403a502d850640b2047c08f2221223635d888ca10f0c5c843516781a6459a82cc46120b146b614292e480db164c036449b80b246b2201c40309351fc620187f0a6230a2c9884341851e0d02907c453262542de18b920e8f1b032c3c64bf3877642da29ec4610a7911962328bf298770a1c61d41158b260452943c477250d45be0c4916ea2cb05448b248718bde21c2516c451145944de1cc913695d30ca45744bed8d462fb2087c10f1505436e35d90daa1471a64851532f950e293c3a48a88a65b113c892532b8a02059c29c53298e2e18f2990c0db26414c9e129808aa64b0d1c94dd29b02814c8e35385c0a643119421085d2a63f43d4042531d89f6161c29a531b8afe120298cc79921791d9e3b390c4a62f116461c53158312141c0b2814286830d041355313853202b2988c03504a60754987c5bb04194c3619b86cea6171174958530988ca105a983c02104d12ec606b8bb0a60b050c22280c08dff1e0c44786fea2ff101c8bf5303852e18f2980c2331e5d4bfe34d86caa5fb00240f54fb1804e3ec47ff8c16a5eb) (ReplayFast.packedGroup 6 0x145419487e906020ff439c81a3037a0c2405e92bb05961a1c5c585450be61abc1b28f7d046a08f47a98df121ea00d4172866f0d4e2bc43b194828d5f4aec194937b18e515160dc8bd4878f15141e386ae97ab1ce428a868724a622044238a3d17330d949604b8b97322f541df812906ca1b5c84392c096a7406c0dc81af037a4aec59cd48113d52cbe58f8b5316722cbc1598f7c91df23bc0114b25964a2e2c5c74b25a91a2c8c2f68b24a91b17c42f98b8ca917110c326548993d613944f35481a912279a408c2b313b11fa6a4092bb0fd206f40dc81af13ce47cc408548989ca27ba5cbc7470e7a2e5a5b5c1f103f2099a5b4cb6916d51fa616587e9060a4432a40c1bd2901520e0a5937922462eac4fb92830e2202c40fa80230886111c2b3548182961fa41e69481017a520ca43c141290b0074137548382964de48918ce70e212e060a58b810a253cd61b2947c94e73cd43608f389403139454249f7887a11042b345478a8e29cc500854113ed383e7078fa494e7150c2a28a728fd30ca43f4548186520f2c3f4c7e9272d08961e58225272d4a0e1949282a6d3016c2379368a8ff1f842ea547d8e8e3eaa719c1d304191fa633482e48e231fa4719815b0e2138ce3f48e32a8f71dcc43a454794fa29b42a389f8a8f351e47b88fa8a8f31bdc37a8fd296a72db45a98363165d2da658f85f116d1502e35b83cf272d1fa60ac814f0fd14a0e172866f01d92e2e5c885ef164d02f605e91229703145c28a8a62962f2c5c5c08b790a8e2e2a5c0c5450a862e0258bcb0f161a150458b4bc589b222ea540d40b0301144628989eb0a22279a2f0c15d16ed144e4f88a690a2629ea113c15b02b23e8a05ec1b903460f2419482e50cd24e5c33580bd04c606f40d78a81040207e494186590372068c1e481bd035e2a040ea87630bc2005c1138143088a19322f0c127045308a42f085e7268102f61e4832905ca19ac33492830d4e075416580bd003e507c09344ed978a09ec13e8e62817b068c0d7832905ca0f2433493970cd64a0c0a180bd024d087e10f84ec81f300a425880f8a8ef00dc8cb546180ae2284a309280a7bf056c442525f90fa497c2f2534b89ee42d299ac57d0de64d2a7ccc16b242538660698191266a19149564bf5a7be09ba3efc1f917e913b610d802283df130c2bb84ec83d322843ef80c080c300ac030400583de00140f44df38dca2f926f4cde91e9237cc6ef4de99bd23e641198e189bd308d411d8de8a8eb16ac7e85473880a10b233fc67f0cf21432a38c1e31ebd51be1468268a8db06340c992e8a8d715ec242545f830a451a951c0d3254540be1e683fc982747e481783f4981f038427a802928bd218e02188628acb113436c414984de00740a442b1856240721bcc6450ac90dce6098c0f06f20dcc62d4c0f982630741bb8c0e98270db41b883691825421e7f290c0a0e717cc0f1908697eb0c9c1714b518d620c6410b8bf487e30efc83943ed83f228aa175c3f105d60fb21b0c36106b60dd41b98b5c86c30d845a0837918a90d861b1836116a131261ba8363189151a61aa836f06ce3152a33c0572725375e6eb943b846637ce11e8f5e9baf37cc11a8dd6a72b1d0ca1d470d889e1c328bdc2a922f54c961479324a40f0ed490351718b6e45c2937c33124dd48c60c99394a2f3044c9184d9f8072367a3bec1510ef934a63128d28a1cb11cc8bc4c0b975e4392049c0931815019e0148066a8cb119c224546388d21252a30c18b09a310143208449083a13f4268545f89623da43d680f89ed315ec7b44865805215ec0908864a7a3205c9e8545da2d238228fdc45d23f511f622f80430aea11f2a2dc2af250e46da865d0cb2615440602591ff019e4402a2cc02d2755515e13a8dcaa073014481c5455a2d249ca8b8c1d722e1514e23f9261227d514613e93aaa89b11dca26486388b2218aa27c28904ad1e4e0248792a89b43e4156801900361124062813f04dd4ae620292b8a84f070ca1381c690cf0a1c4334e5982b63962857d0af0bc9512e360857d0e9d469e0be91a6a893205c2f2544787360e14136544589623e12682cd051df9510e2588fd4a6af4d5c1064e5f9cbe391a122c313048951060088017010d46fe8df830a9eeb09d413e8f74a87f50dc07b543d896239baa1dc73b0e82323aa1cc32d26e150de141827d1e8550d607b8e5704ee391a869d0d315f150ce23091bda37a02e2a18c453242d50be0be919f205e4922827d29702b6413a97ac04325ea48729c7c3f703954ce62798575256911f69c7847ca16b00b48c390b5267128de3c48a36a3f715d423e925f20b11c3638691faa42f058c90b472f88e619343978660a85b0a7496f542b8022484a81fc189207d50a6056801317c9509e1978126a6c315649b0515d82aa45722d0c0270139088e11185a10bd1469e23184c3234e1792937c7730c1a1b32843c749210d091616c926f048909fe13f827904ea3d3a13fcf7d04fe3d0a733c4b11f4538ce73381511c65509639d8a4ca8474f2c53e542181860f5c06045558aaa1534224541f806a083419392e921ea039aa0ec155012d503e251811301d94f8e34d86cea4e300bc9d5510fa4e24c5a806c02f050640b421a8dca9afb015c2388418807335f401c92a719f535ce0b79214807350246be802d00724eac6894039a81e)) (q (ReplayFast.packedGroup 6 0x11643cd49dd89464fec5218d4113ba29841688a671b364fe49f58a691b0a226488d8d3894d30b3c165804908c240ec8de879f0f4608ac52282351ffa431c8798d9f1a720af401a8287041e026c7d085a506e218ba533c4a327f6290c6a089dd14d229861688d011a1233cc22e93f924e633fc23f882d21e60aec44c8a6e93bb290c9fd82cf059a27746808cd3140233ca4eecd411486128c4ee8039147a29846cd49dd9a82290c25189dd1b364fe48298ce893bb128c9fd8d41059e0b345338ceb1a3a453c01e89dd0f21299e9fd8d4114ce3354534d3f91b1d299e38a8d12948735042518653148629a41158a6714d929be11a8cf694db34cc11a8d7894d736bc11a8d3c94d333ec98c82cf059a43cc9f882ba94cf00d49a34a438cb2194c9fd84a31a82290c6858dad147a29869fc905294870bc417e825d05f60bfc5218a6119da334c67893f92236223c66b8cdd050e4faa530c2cf059a299c68e8a6119e5299e16782cd14d234248a787990f2215a481a8a670c5529a601e82cf059a08f49f891bd057610d492e87da9487344c67082cf059a290c684914f0f321e442b4903514d2299e21a93f12275290e01e82cf059a08f45338435148529a681a862d0dd2299c6d78dc50dea36946af844b267e34b41fa8da90b0613ec0b9853894cf169416585ab14ce082c9aa802519f6360488982871aa5299e16782cd19ee29869f89052948b189401c82cf059608ac11a8d39006a422c1044a11942628442f68a0e947b00e4674865319dd27eea1d82fd05f60bc417f8ced046a335a251c4a3147a27ea521d3f12379290614e90351c1128f66708a35a7f6344c16782cd140300f4a0249ff88b615e424090ad0a91277681a89dc93f7195c6b349f988ba4fd24eed3f11c11128e32786571b3e1954251803504a64d542d282cf059608241668d4127e20a1c6c08d53111f1bd41f28def0c5d128e32a86570c9e128c019888f00964554064910b11220664859488fa43e223c7c68d0d1a8a351c22e90b91a9615fc2408825206a5042447d21f1b3e19f433882f1059e0b3413793eb053a0a349b8871b016a223c6c28da31a323e8481d83e51c05223e16682cb2172035444789dd1f56369c51c86f913eb28d41a98a4493bb144c6ac8ae71ab9223e68f8d0f0a270f9451c44a3a43e0b3c166826f27f60a746a08cfb1a6635848df8d12893f157c1ed81170e6e19ec26b421b8786040c3f541a38ab2381205eca7914f61cec53e40799a4a06f403c80bd072e0e041cc83290372068c1f983f920ee29ac103821b093e01c4289449f8a6e1a9c25c8407093e48a210dc4b5017a01e44ff81bd03720fe4194907703ee081c53583f303460e5c1c083990436144c2518b388a270b2c0439441009e43d40a0940b0a25128e038888f13ea22e45338a63147a04a4307802309be29cc2518a60911f223c53c8879147e27e426d860f025229b42518a72911f136427288c314de008ca0784a389462eac80b4811829a3c0a3ffc9dd1022276a357c3cf0e6d1a3e370904883a738d40a88e6e80f3349405e839500f22ba435486af059602a41f993d5206502a601a868e80f306e405e8397073206f410d80bd03721ffc35781d3072a0e5c1c0807901523974433888e80f302f40dc8079072a286a054d2e70151279601980a88fff06e40de89ff017a0e543ff80bd072e0e6410d89ff00f21abc0e980bd072e0e6452a89e514ba068c1ca839707020d444fd86292536025450049fb94fe29044fd87470d0e1b5c19f8fe51731280695f8f3693ff1a7405e832913fd01e605e832900f21a744ffc3f90d9d27f62d58f88912b1174a29407980f206e405e8395037a1ffa03ccd25112a06f44fe81b90d5e074c05e8395072e020403c80a91f36397414191171e9127f60dc80bd072e0e6410d48958652049c05e83f3034606f444a81b9072a0e5c1c08399010201e44fe91ef1c660504a058513272d27f605e839523e206f40dc86af03a60e5c1cc87ff0436223e7ba888e912b0fe405e488f9d2209dc72647ff943e288c2728a1c8d5f06f405e8397073214dc574838110cd1a3e1248e328a274e2c2894547806a3fbc04341d383a6502c05e8399072a4cdc1cb8381037a06e40d183f307f2051413393970a271ad435d85471a5636ac357868e83a706e40e945119b6a398411d8e4284372e0428841d39a4a086c05e83950a262ba40e980350419144e05e8399072a193ca3d839718d606f41c093290ca218f40d18441028a144a3f4c1510fd1144e289868f0d5e52245c087e9829a3a4a357c6af0fd204a44f5874713e11fa65228747147d1abe4fc874713fd1a3e4f78a43025227f2289cf1d1e2a2e0428989eb0e8e27ba28bc43f0c79099e4fb863c843702f41ca821d04360e0413340bd817a1fa428b821d16d6448a10fc43f043d145e84b85168a8b13944614517865248142a28517037202f452181b9037a02f42728a3e8a2f151419487e9060206f45a983fd0e72068c35785170d1e0d9436b8b99112a223c44187f705ca1a9c19f87ff09ca2e6c92a8bba8fff068c0dc89fc867f0efc19f46af837206f453d8545037228022a2c1b9257629a40d781bd257614dc0dc8a6316a60ca43f4830107fa1ce40d180bd257614542a28bb718ea0efc09483650dae43043ff889705ca1a145cc454596a6) (ReplayFast.packedGroup 6 0x141c0088017003e298486e80a50c76407454a866101ba183c0444cdd864a0e541fe4cdb891a335e3078426876700bc1d94c1b9fa651d47ad41fb83f641c2595c35f1655305660d8c1499ab1114220849499a715fc7059194999f40042414ccd852a4ca2648c45d219d31d651e8dd294730a0c5738a38985b43341854ae7902230b4615814d005a056463a85931e363c2460b8ffd104e4bdc0c08ae71e2d31d678d8f1d182e31ce7fe9152985f116c2bc8c2e98d709f46e54c2fa19a305a616c14d02b23c240a68c2b0c4a00e497088111e2e348c22d828f0ca24ca478e85790902209c7fe830b1de241c42df85b7147a191c8bf91d69023053477e450b851e09a2141c15b0506053478a4283829a0a0c6e7814b0a16112c2c884fb1766119c70a86a1097241b42038e3c8a17053406d859102b2052c2858e9f1e1234846919287055e47fc819938e8a170534990850b005a204460ecc171df920463c888171e22416478b450b8ca603da268c6c103dd0a0e615814d02b230742688f130b22048401682830a163c4497a913f1e2e1e1427d846718ad149635d86b90829142e2258f09050e4ae427d90711e2e0a742318cf4850730ac0ac814d183a1344789844b0b2200b41418525257213f47848717051e142c9cd4525824244fc3c28f1125ea4ed478b4283829a134401e81211e363bc4141852489a3053460e881109a23c02408c4d1185605346168e9d1c324bd44084c2d9d3e112c069846b1c32518477f44d1985a194c268802d029a407c3c38ffd182e3c6a616cc1d1473053478944d1985630740a6815902963c4c021802d185a134413e8c170f2a1e2451c8d891d4928e601d80d320520a748298f1889a3010c616844b0b2200ec74f80d3230649a42688f0b1e423c9479187170cba14dc79392ff0d8215dc51c44d1889611ac06980c1031649a42689028985b112c2c88e9f1e22107c8c14c2b829a30aa60ec14d183a30ae0ad8f148a17142c99b4c1f999a333c3a48c90983b04840a6802d183a4ec404c8ffd24ce209c74f8f111f5a4bdc78b4c1d829a05640a58c1d1a8230741388c1f05063df444a8e9d08ee1edc1568269003200840ed8dcd0186407478381a70e2e438c1d8939b0d52400a44ac121005a225260fcef122b641c4a168e9c983b09c48ee827d183a3be43288efb0c9e452c7af92cf105130768ad9071053a4b7c74f4c1b983e307439d8c1a983f1d0c39f8c2a982b30bc60f87491859285614481d5142a44525efc325065a083a5eac02122d52f1e1c5826c97771a842594bb78e0a1c4c8bf42a789e61bcc90d41d983b20a9c1344a67852211dc156826904d6006401080c7027e299a5ccc0cb28312e2e36e915697030c04179825c89f313e48af4b6b8ab630525a9c3bf218205fc3e087fc8487085415b8242967305949924af1871e18f2573c4fb1cf920be000882e93ab15c427989d4905741344154a7f82861c42539c05108460222537d261232129b613b8f7c94d73d040304a69855a519a3d2d2490f4a21f2533c45308910cfe36b833e94c3119c2458448948b08f479d4a4387ea05f427b918881f3361c6dc80f8947b0d244334a39891a28d62488a7894431a8c1724a15a3620842509c2911785016e02d85e70831152622c84c30aea1522116cf3b24f211fc44a822d046e209481a80b707864fba508c2832269281e01e904a940b15fc2424a0186621b324fdc3cf1c090f5e1eb919a93bb1a441b582d88d8f1a6c986468187464212338c69d23d90cae34e832b05cd046608c8d8c80f33a0403c410d893a0432045c393249d013e338804f009a022a338c085010e093481945f58a5612ca2e1c4f52569144e07080f8813f502404f44a380ae11c49b342fd97be302439f87490e963332167c73b130902be0b780ae859b18e439d898284af166442a88430b61035e1f282bc813f277495380d713ba128c340867105fa0bc416782cd013e367c51e8dad0cb2353c12e86cd047a095c2e1826f0c8228442488bea813f128c04f8d7884af0b2c8a4409f81ae33844ee80d704ae128c04f8d410cc20bc417e825d059a0b2c11e8a03140a281c51a851305263e841a9835f14121db450a45138d0219c42e18a211a71027e16782cd013e336c6a380cb1402343204fc2f105fa0974165914905e20bf412e89fb0ce21a042e1851308564b442028bc7013e442495e803b1a2617d467493f90d8d17d62fa8f3b1acd144e9688be884af035c25189dd0cb2144c06c844d05e20bf412e86810ce2095c50990fb0b8634bca0d8a218b56283a509cf8d0cfa19c417d82f1059a0b2c1fe871b1a7e1bd44fa8a3884af0bc433886cd089a0bf412e867d05f60b2c51090fb07fa1c6c12b823d142628145048a1506d61d247d54a218d0219c44fd85c325a2283a289c4a31af1095e678851319b9035e6a089dd27e6128c52180d704ae189401c8d9b1b0a4fe452280492865095e06a93f300660bf417882cd04ae02d49fc8ce704b2288401d8049221234dc4564a21a4f2366c9fc8d39046a46f212bcd9f0d0219c42e094031af24b441468a2081af1a0425182fd13ba4fcc2f486710ca6196412b80d70b82513c14682f105fa096433886cd0cfa0bec1fe871b14c2284411a8a6b0a2634c2530c2f105f60ff46d785131abd290e9fd8d1293bb4fec4ee8d128f37))) (q (q (ReplayFast.packedGroup 6 0x1a1433587370ac60c7c29b831515422a3c54e8a6121ba0ef4358821901ba18ec39785eb0646487c54f8105062e1d1c08087da862b027c35b86450c8614dc05283150f82298406e47c18c8a18fc06d87b90e5d0c5618a86450c7e17ac19184eb17222cfc58986b104321f0442d84e70e522dd43528b8e8a6f489c06343238cae193c052869b0a6e115486e431f8c8a18fc5848a91166a2d3410c8a6121ba1ac431d872f0bd60c7c3e084eb10b62d3c394860d16950c7e191831f169e48cc58d47bb85de0e0c37080a50f761ee486e848b05de1d8c33086af0cf619141fb81a7079e06e41c186b7013e09bc44993d9003a006406e830d0236487c26747bb85de0e0c0d386430c8a06fc35b809f0e66158c3dd849d274d029605290dc8f7706fc322863f05de0e0c1cd839d0dc214dc3dc87bb0cae437405284548faf4f6418647bb94c21cba3dcc63b21b91b3e27584e10d9e2df20b0c3cf0ec6337417783830736086c0d386e107ee06fc0dc816115362c3c5a48645062a03cc5b98b3d27c62e1c35690dd0c7e18ec5c282190f82216c5b3928b21262e0a19fc67b0cd612e20b0c1bf079e1d8c66e87ed02c21ee40778c6082c3086c42181290ec60bbc1a8838307360e740d386e1028a06fc0dc8b01067e1ff43dd90dd147202940b08857014a18ec71f47b98ec60f3c66e82ef06a20e6c1ce821b037e069c1c1814510861ee4081812901de318c36b8b530a7e1f5c35748578de639023dcc1290a1e28e4077816118c61ee43fb833e90870f3c3b18cdd034e06fc0dc92f28fdb0f3c3b18cdd037e06e407880f515951b8621f84431fc5199647388eb03c623da1dfd485028d086e0d382ef07360e0c1e7876319ba086c1df86650dc2314a332c3bf079e1d8c177838319ba06fc332869b0fda313c2738c4c8fdb0bbc1cd838301e603bc5aa46658ec60cc436743bf85de0e0c0dc821b15be1b4c56a421b879e1d8c0dc82ef073a0e6c1c1835119ba191431f81bf04362b145498ae115822b7456c83170e8e086456a884315721fb42f8885684370d44191821b10860efa10dc6ad04362f345cf8b4118aa30c46288c4f02061a1c10a83c30be21fb43a386650fb7492c362421b8d5a0b0c0778b5d16b22c2c5ab8b1d166e1f6c2f88747043621fc92048578cc649049ad85d48fdb13ac3f68adc908701fc30d8609052a42423f6c4eb15722b1457085f10d161d1c28a909b0d891b860778b5a85df0f3c3b1909d19ba0bbc0d981b9034e33a437047db842e086458c47c18206349a370c6e10c8a190c4218d5a86bb13ac46e42ef879e1d8c66e909d036606e40d38ce9037e1d7c1ee87370c8a14fc5d5863f10860bbc63c8abd0b4a18d48448bb306ba4b2c3e087db06ca0d7c5a647db9f563ea437987471e1a2ef40948b848f832e4c5e08c4718fa2c1a1aecbff17a2301c57e8ace85df0f3c3b18cdd213a06cc0dc81a719d21914421873707fa0c3c0df875f05de0d7431a9089212631bc62583bf15b22a4c3e08ae0877f13ac636435d86ba0efc5cf8b0b01de2aa21dfc2170d620efc63d8c5315be30dc43882c302061f6a1dfc3bf189e13ac56243bf842e1ac416183bf020613ac63b8c3510e21f6e1e187ec877f085c3588adb1582233c43883c321ba216c2ac87f5020e2b5a1aecab917ae13ac5ec42ef879e1d8c66e909d036606e40d38ce90c8a210c31f8737175614fc1fe830f037e1d7c35b809f07ba2abc1ae83bf0c6a0bbc8bf90dd24121a3a177c73719d21914421863917662abc5d5826f0c6a18e410b863f0a7e008486e82910e22156459287db156e0bba1dfc3dd0ec60f3c66e875f213a06cc0df81b907fa0c3c32287370a7e069c6748bab155e0d7442183be8f831d1c1bb8faa85df0bbc56643bf842e11cc29f83cf0ec60ff4187875f19ba1adc04f826f16ca1c2c6ad8013232e215c2ac868f0cc2346c2f587db156e0bbc5648acb09be2b42177c3bf058a1ac408182ef0f8205fc0948abb968e13845a44ab7877e0b143588ab702061fd417787c310b61f043fd85d502fe198c094833d06be2e245ca84df16fd2ade1df82c50d622adc08387f505de1f0c42d87c10ff617540bf866302520cf41af8aa0956f2bdc54c86a501ea2bb23edc2170d6221c442d8d270206041c3ed8ac89087029431d870a8fb721c442a88430b3217bc0f186950b610d761388ab715762afc2f692ed06ba04a47d58f7d1e1e0b0432786570fb643cc7d48fa1218e20b4242847f0e8e4eba55bcb1b156e2f4c5818bc895772bf455d8abf964e03bc55f4abb959e2c8455d8bcb1607086484c4afd86ba0d7c594908916452b3e1388fab1efa1d1c16087db218e18bc7d486390c6a3012557caaf173a2e6c2758aa2955f2b3c57e8aaf156603bc5894aaf955e4bc45874aaf955e2c448448b15259a51f2557c35d1f561d1c2758aaf21122ad257ecba717462e9458490891e6a2ea2567c87110aa1f8c5678aa7174e13ac5d14acf8d2a078c16c835d25dd2af631f8737175614fc3228c79157a2efc55884eb17792af65678bff157a301a567cacf15fa33445818c4518fa2e3257ecafd160a2e4257ec5f318662bf454e835d02523eac78785810cae3e82619cc3309d62e12619d099042a13ac6214acf986631945a68acf18fb085484c4c7995ba31f42758c7899d31b8c7728645228a) (ReplayFast.packedGroup 6 0x36c14181670b22111c203801b080a0d3c0cc888b0182158c7e18f1d1da21ecc7ed434f8506101c25c866b02e6036c04f81670b22052c00a801b069e020c37081c902f2101c25c86a919523eac2028fc30eae1c8476847b3a3f21ecc82c4757880a3f0c203801b088649a4a10818b099e3f6c97484c31ec60b5c4aa4721805a012423090368dc30084a1c826e85070a0c3dd875685071b843908fab003e0a0c98a87bb080e1014267815b20223fc43dc937c8f77111c20384b509721a849dd47b989523f543abc447087e274a390c1590dc3036c454436591da258c1b2898288eb11d424b420183ea080401144efa47e13ba367ce3902a23a12331c66f1b29185627a81511ed117fe1a3828f253916be1a68cb885a30b440758dd28b3f3f6c8278fd48a871da450045158a06374a25bc5051ba512769f5900287e33eac13c8f8c87a7431c41c857f0de64edc6e2436d82c63a32176c5990fc21fcc1768728867f1b6c34b87570e350c8e1cc876d064a4dc218fc1e10c521a342f99255110e220442788470b5e198c91c431783aa0a1c87e43138dbe1c82175c6990b810b8e4a587491291039e02680e685b30f341e580c48443088434e8c5f0d36326407a8b6f035a297a110c69d18be2bac34d80f31931086e2498660834332d4644831d0436317c0d088870fa20b6419482eb184a08841a89247195e0b8c65b837106b22dbc638935322462fc40ee85f304860c4a171c32906a2491c657831d17da0fc41718b6f17e207741ab85f3062d08861758c250436317c16c8cb5194e0c7c1d092bb04410c7e1758c25196a086c62f81a11102211c6448ca70e9a32dc3bb86871f560e241cf8c7116de145496042eb85b232d410d8c5f034222248418c89194e1d3418e85ff06de0db465b8bed16dd0b6688c8ca68343329c19f8c89194e1d342728c990d5226541948ae925760d4416c8bf124aa150c6578c2503ee081c15c8e8109be0f4c65081a1035a127483582eb13ee2ecc25b42d989be0b64650421b996a329c10d822189ca326210dccb5194e32243a6861509be32842758aeb0646088410d8bf105b341bc03d8a5e843732d492085eb0d160b4c18e821b0be232bc65986a50b3e1904620831f101e1f9416c81dd0b8d088665a8c89194e13ac575874d0c2a137c650924106461a2c18e82210fc6203436742218bd6265416c81dd046a2fc4199822111191b3e64484eb15d60c8c3a6831d0bfd185665a8c89194e13ac57583230e9a0c7444490830bff32ac5da81a114bd0c8e1b4836b16de32dc2728c9909be14c435083228a87139492a8c99195e080c57443d389be049c650808700a2043a045c13307a6022a1f8c3a10fbd0ef634486c4867f13ac5754323896e1274650431f876e0fa210dcc5f03c632d42f9868906420c8c18f821a864732d462f81e30be61a24190835104370b643f387d10436090c659864118810c7e8398cb703c617cc190836906a60d9c5b78c71184a098c62082430fa6222492a87390e9a329c2979094862f090c638831384c63102175c6a116de0f742b68bb5038a0ee41898ca10a86041c26f8cb50d8e172c39c82eb101e202c3f287bd02fe04a46388391071a309462f82c3197632bc30a85ff17e22d4465943138d42043c835849d08da458425b424b8d3249ba10dc31903c61a5442c410389f614e2080c1b3034e2c5a052c3cf05de0fdc052876313f615640d3853f07360e742208bb30a0e06fc10d81b906a2337419f824b01aa04040818313062e2ab455a851502c21fa43a38ab301ea4f8c55543178252058418b8af50a2a2bea18bc12902c2041c19186d7160228e42be8e4086272b2455381070f75040e077810314720c4c09481611c8215fc71c431389c22e82081cba318c604a408187da82031d8c052864513f615640df81b905de0e6c0808b3d151e138459d41018ec6029431f89fb0ab206fc0dc82ef073604045c28a9d09c22dea080c21b077a0bbc1cd8763014a27ec2ac83cf0c7e1b841fb81bf034e0b140dc839d06a2337410c81010d9e2a8454c8107063e0f3c3b181b905de0e6c66e8a91062e0c4c1f846cf957603cc3678b7916e6138c9f18b868d9f138427586cf16e21a6c5be424b867e0bbc1fb81a70c8a092c14680dc86270c5c1898a9f0c322a32370c6b10d662dea19fc763014a27ec2ac81bf0372124432b833e87e3417454f433fa0ba2b9218fc77b0ff20fc2080cb0f161a138454540a58c8a0bbc1c181a70dc202941fb81010496037424590dc84970f3c35b809f0c8614da080c76305de0e0c37080db02021ee43304161947238ea080c2ef01b60c540b0821b034e06fc0dc83cf0ec633741a88383073a0fdc080838307ee0e741e787630d6e027c3218b650fae092c39990eb067e4e6a125c6b70e6e4f4c34141018bd61adc337866b0e6e14fc31f8643243e158c125810502020c7c3e087ed09d61eee55387bb15a51fb663387bb174d1f0604f92330c2e4b0a18fc0ef0f821fb41de831f04320c5c18987fb02520c8c0bf866328fe1efa3fdcab324662a8a3f6caa50f762b0a3edc6d716a51f065838ab10f771b5c191c12916a50c7e1de82c50d6208643fa87c310b61fec2ea866306790c560b083cf0ec63374177838307360e7410d81a70dc20fdc0df82c503721adc04f863f0c8a190c05287bb0cde)) (q (ReplayFast.packedGroup 6 0xc8c108937493ef102420286b90bd22edc4e9c2f520bd26a62048405138a429c494499d881210144bf90a7122d256e318809f0332102420289b90d7217a431f8bb705ea0c044df83fd0e8625f2473c8430d4e17ac0cc8409080a256c115899d0bd2190431f86531352239c21589d30be626f439d89be93a7066401080150036271c4e4873f0e7a26044d981bf045126a601086a71086256c4ce86410c6a09a24cec199080a27044e185f30e8e26e44c78cdb1361256e42186a70bd6066446e89c10ffa270c3a389b1037e230246ec409080a429c31f8925124e1cec49448438bd6102420288430bd20bd486448db924e1cfc49448438bd621d435a809f0d4e008400a895b11b618e431890790d2e2edc10689351246150c0ef884312fd236e2f586a70332270c46d89c50e7e41744bf48db8d4e270c2f5843f11b625fc125863d014a230246dc199080e10143a589b117ee4bfc46e899d09ba26a42a884ce8d4f17ac0cc8021002a027c35388db13ee2a3428b821120f21a8c5478a9113a617b43a189bf15271adc36d917e952326042f6897c951f1a9c54688db0a2e27dc0108015042217341cc8a8a951b27dc46d86a70b9a066431c829513a617b44de8749151625f24e9c8db0d4e17ac32989d310ae23dc46149dd86222772545d439213a522a530c43f176e0a3c31e49f78bd6236c12d86a713a6215c03f88bf0bda230a42bc8571319274e91988db8d4e17ac20288db0bde2634329842691b717ac00a801b080a24842f68919124a109ca398bf70922020a421c3671e9d1a9e2f5863511b621643ed863511b617ac42c86310332102420289d31086171c35386a513ee17c44d3895d133e10ac03e80f311bd27de0cc86c11249274e2488493134e249c4928747123d269e2f88990908741a446d8635266617ac42c863103321914421832526e2266e1c08cb8908722042f889c71086272246dc8db0ca6428c318819912aa266c46388c50e76230a4cdc5eb033223dc47349558c8a41a247bc40500fe10aa46dd0a30c6218d42f581990042101412d88db1f0224ac2028f570456173421f80150886193414e905511ee39aa46dc5eb04b6428c31886350b9a066421f80150886236c4aa864d2872305413f88f791ee02b213fc27f1cc6395c1398e4692ab0084495c64504d1247646288c30e9222d246dd0a3033217ac20485c70d4e194c3188635004209a414e82ad0c8a4dd419683b10296236c7c192731d69236e60a85eb04b6005446d920f11ef01fc473c99113261cec4ca48db91b639b49398e2491b709d45d68f58919b0b8c49f488d8812101c466897113060d9c3a1895f111a272a466c409080e0dd41b7873b129e258c4c2888d8d4e41d2440c80d124d1f6e3ed88ac90b310240108015251e1a642e348578bda26423fec7fd1385210e39f8980901b245c3a489248ffb27043a4897e8ff725d44c8874913251fe646287f3836a26d23f6c9570e8a25823f2c9910fc7137c4c447e191a613ac4c847df880e101446184eb09be229c44588ba8fb717c446147d7872609b23e9cbc704111f064a787bd81ea25da3ddc7bb125a0d6c4a747bb86aa0d4c49547b982f21eba3bec43f002a02b41cd80aa85074d74438419983320a0c0108015080a3f347e184591f1a1ee43be8e770f763b440678e01004e4ff47ef8dcb1e5e09c413e822b041a16ec7f047bb8efa0a0c73b87b91f9a1eec5738c3b27711eee3be8e77005a0a0c3dc8f8d1f9a39dc2028fc3012e1e4481a903b053a41a473f84ed24ad1df60cc80d51c0200a42028fc30332032c76880490f720a0c7e68459087e0ffc7db828902c605c478e877d1fa91ee67c684051f860a0c7e681991ec61ee473b80cb01aa3b44700804924c6462a3dccf631f1a10147e182831f9a1e2e13a93e6833306647c64757884e22da0ccc199002a39dc8688fd5096a12c445c419983320a0c390c4050a8b10a445b419985063f342a288b7002a006c2028fc308b2066404188a7234618747b188c3005e09d427590ce833310147e18447080e110c00f888b117643b42618fd51fb640fc2c3856315ce06644544545916e0a0c2028426891f46ac9394283891e15141418021002a101439089870dc210b48f98aff0c26254c48d820f0eae266a390c405050638042478721085a1e2c0908021002a236427288df23e62bfc30988cd041e232c3ab88da8f170a0c202848f0e4210b4203888b0f16136426d861713651e2e0108015134a13944d591f315fe184c4aa820f123a269c3abc1e31ec51c864c584d909ce1c0e4c488a311a5123e2c58407080a133c7e18fdb0986262424788ba8d9305bc8cb454589520a0c20285451cee12d43dd814b02ce3f0c7008f1d0086009c07081210f15151600a80d921a212d2141c2830b2212d420384050506162c26785911f863f547ed84c30962265a141c28301b610fc2218495084a15143648e770dc242e425a46e193321b844cf46c9802a006c36446e1880e101427584df11aa222c4cb46a98d3e17022a2c4a90506111c73b928528850a0e1418fd509620a0c06d84b511710d3e2a2887885070a0c0a580db088e10fc2c8816702e60d3c29986e91f56027c223843f0042110c2028fc31b063c74381802d1fc20a1404e91070f2210e481a903122be0cec137944d053a40ec768434f8886) (q (ReplayFast.packedGroup 6 0x4dc40d981a7037e0cc40a18f19029e23ec47a86450e8223fa15fc6530c9e0afc11585168b730c8c202864f1f7e0b3415f822b088e110c00f88431d9a16e40d981a7037e050c78c86531f9221f4412903518ae429492445b98ca6145e00a801b080a4d049a4435586aa145c4db873b1369145e3a0874713950d564e389c90e7a26ca167c617116d02b605881b301590b36166828f059a24f41aa82bf04560c8c0cc892d056624fc04f82cf1af62edc28b898310b2260439d864513090b3e496809f045600843d1826d059e25f453081e11a690b3632782cc859f1024203860d0c6216e44c0898320ea0b3a3d1c021002a4c3a166c355057e24f4166892d04560c8c0cc8021002a3e9c1398f5f251e083413689810c620cec44642cd92a60a2c51587a306aa066432282cc8f470d540cc86391306254c1458a2b059a193c3d1495386aa253c15f822b004200548458355057e0c8c31a897d03c6193c7af494b82523c220efd3ad03be07844ac49438c26264a1aac355127b0c8c3278f888fe7183c30687fa86ab193c1aa45bb8e961d344e3435583320afc15b835507ba1fcc2dd86451199232e1bb89c70e9a26d22ddc7f303320c8c1f28fa7057e0ae415b835510ea16ec3a5887517ee232c322893c91974bfc465899901e62362465c8cb0c8a250a465c0f301ea229c0da88c88fe70c8c0cc83e51f4e0afc15c83551196239c43a85bb0e7e258497f8bf7134603cc47145bb9272257c31a829528e226f21aac32303320d546bd8d791f122edc1f28fa686ab0afc0cc89ad0b760b2c35187f3129645fc36d86df12a60ae47be835512de1d0c4b94953919618e449b48cb8e86232c49d494b9a860f946ab47f380421b861d093be8b7726b415f822b033216ec370895312b608ac31280150036252c0448083084a033c06a8333176e1adc6a18d6b1a2e33f43f982b90afa27da4a9c9a9176e350c67282331a69252e4ad87170e26101c259894b0456254a4adc7171ada35bc5db49538d724834258807d11711b8615f822b0b7626b40cc843f0812110c4ad89531aae26747be8feb056e0ae47d1857d151a12d473386e1037622e2546c015003602240418425019e03547d08ebf1cc627de82d848492a70afc11585bb033210fc204844307ca350c7a18feb1f0a12d44a949ad857e08ac0cc843f0812101c22186b50d2e41048f990c505e216ec5db8feb096626b41f28f851e86254e25882d712a526b611580150036267430b80889353350467082331a6526767be8ded04663d3a2ddc021002a16ec107495b9a820f946a9494ba80e2eda4a4c7450c8a24a248ec61b12e917d635085f49237186c3fd48e793921cfc4e342cd93020b344c248cb8e921d0c31c89ca8fe7232c3a1809f0c722edc3f989369197027c31c8bb712761fce15a8d428dcf037448e45518e92230a19bc387073a09b2199c0391acd0afe32782be860303cc46842bf86463e246bc8d7b03320c0415f8bb70c7218c47d388e707ca24b215fc3010666145c15f90a310b10afe0cc83231f120afc19b85170812101c44083270fe626044a7892d0e761d1c1ba898512f63e9c1d486e320ea154435286e68fe70f943a483771f4e0ec41afc1b511850cde4938983066a0c9c1f289c71f4e23143a687f307610cce18082bf05ee101419b8335064e0ccc1af89c712be238407989a109c62a0c4d6435f857e0c0419b833503320d7c1bb89810a171d1c4bd43778e921d2c4d9435f83320c0415f8635066e0cd419383231f12142c204840707ca1bdc4c0894f1fa21cec1bb835f130a23b44b1852d0d5641d2285c323051e3e9a19bc2bf0332220443a83371226232c97f80f312350c0615f819906620cb44928301124e1cec494850b014a22b2285c2bf065a0cc449281990602249c39d8929064a244c191890f06ea3e9c322850a860318e431888e7121d0afe18083231f1235e46bd8199057e2edc7d383e50c7218c4473890f151624b2473c3231af235ec5db8fa7088610fc2048feb1f12008400a82731ebe084465c88dd8dbe4212373c97709b625e2353c02122e90afe18083231af235ec0cc86a70ca63f243738a8b0a16191415f48438036110c06181a7018d1b9e1918f8903321b9c32288dd07ca3e9c473894b056a210a473c6e70c8a1e8a46ec9830f470c8c0cc8021003e09a4137828f1dca1b8c7d3903f0dee3f42373c3230d4e194c7e483011af235ec0cc948b057f4dd410e825d26ee0a742028fbf08b23e246bc8d7b088e101c76680491c1246f43d1827121e6145c15f8dd307ca1b9c1a48fa690870a3c49c46a786463e246bc8d7b0332249c3538881122e1b341f2869914c23e9a353c19917aa0ff4285864512521cf448f81bf1159142e010850a86030c042028843064635e46bd819911ba41fc5304301881210142f4830105ea17341918f8903323e9c1fe86a6908717341918f891af235ec0cc8bb713ee3e9c353c3e513390c8e20484050bd61a9c42188e70c7218c44a4895b064617cc4c790a7123125262048021002a10144e089bb126e429c3208925041a25240f082b31e850c8e47386310c72027c35385eb087e102401080150886256c2f983230d6e1b6c7f58bb7210a084431f843f002a248c49a825b04fe01fc05643238c6218e404f819913521d0c4ce89f71246522c1968021002a) (ReplayFast.packedGroup 6 0xcdca3c83cb073e0e3c1bb828704b10dde0cc874906be0dda19acf610de63d6a12cc2bf097206643a580f70de63d6c12c83351836185c4a881e312310cd64d78921066a185c4c64335857e005400d821b1fa22fdc11d80831bf1096619a861904b24dd49ec43cb8042199430883cb066a18649ba826887970afc25c819901ee1bcc7ad86c9079618a40ef89208d933d6c15f84b9121e47cc0ef466583320afca3c8021002a1f4c0cc82bf28f2008400a861121462f1c108461183321d2437480211256239a19bc337014a151615f871f074a00843eb4337866e029428bc19906ab16ec3fc4337814a0cdc1aa85450a2e0e7c51545178a8a145c4af82bf097226f449381e31eb6184436384b11341184620386110d3612ca308c8e101e6268225cc4090971151615f84090a8a1a644a185c08a8b008400a91f3041e145e57f899286ab008400a83550a2e084484f820c8a2f008400a90a3251d0d5605282bf08120f2c1aa84b98d3217221e5c021178e28aa1aac337137a24e40cc802112be1a5465d81e50fce213c13486410c8a270c2cc85b1132617bc57f88da866f029415f80210e3e1a5c38c86df074a09b2052c085057e0664476833706aa23ec052874b0e8a23f447f86970db61c62052c0a511d60d548f988fa814b23d41aa88fb066e101c16983cb119212e447e86970976029225cc2d306aa23ec19b808511da0afc0cc8409080e1ba439f947911fe0eac83a869b01490f2e1aa88fb066e0afc0cc8021002a2fdc3b3930d11fa1a6407b86190de6083c3328f5a86ab0cdc04288ed057e06643a4874d0e8623f447a88ff0eb61a8447884e911920f2c47a4337810a23b40cc833706aa23ec3a688f50a5623c427488c9079706ec4544355810a23b419b82bf0332102420386b506aa23d43a288ff073b027c383833e86ab021447683370ece232429588f1088e10fc2038405279a0bdc08284dd11e50cde0cc8447087e101c47e853b0e9223ec18ac69b09710b3635084b8815b008419b40a581e623c2042c085059a0cc430b86030c320d5418a80a50efa1d7c9b8948a814b021416686170c320d5418a80ad0c060cc422180a50c9a0a349b84355802a006c04383238372022218ac0ad059a0cc4353838300420214137861703320c8c00f839b088e0e0c0a3839d27760d540df81d306290d56223839b073a4eec00f8383028e145a191c2ad01ba22da056c2bf010a0b3430b80ad00420cc49b88268815b02b42a2892e859b0afc04f8085064602b41aa82cd0a8a0f2c0df88ae8a8b008400a84ed10ce0e04308820887970fcc05681990812101c00f8937126223a43a08747127624e435b92770e0e0e5698a81d286ab0c8c05682bf033200541aa943926e20c943228faf09da22bc49b893b037e1d04498435586464c1a056c43f002a02b2191c0850cae0c8c15f83550e3e00541ca8843227a098c7fa4395857e021419183550e3e0e5413880f707ba111c21f84090042007c20283cb0366069c0dc80a50a6a050c80986a121b2151414485c9226e45ac137886d053a1e8c3648f7d1a523e823d1c4051dfa34a478946c9880a1b24694814f1e551b267ac814f0cc91516010801500360a6c06e916b04a6022466e909315290f2e15f808506460d5438f83950332008400a801b003e434414d916b118621e41fe874117be231c36d9088872b005400d8405037e06f42c888910a890d560428657064609c404282bf033210fc0108015072a0d541e7909d014a191466e83cb0156058c79943cb8812008400a840705362a5413785bd20e90e5607b843f002a006c20281bf037a06dc0558891118a1bd47cf8e631f4249646f6432383320e541cd8323037e06f445488b301de229a191c383073a00841aa81118c8a09ba042c2bf088e007c08883230efa1984166808507060e740a393bb0a2d021615f83230cc20fdc82e81110efa0664010801500360f2c276826910ce0aa43228381070e0d547d7848d037a021412e45b98aae1b8a28bc1d3115113b6a1f9434879704444574323857e0c8c07b8111033200541e5829d0c8a4dc4198832509da145c7d38f8904f622bc44785a51529145e15f8111079619149b8833109da0c8c00a801b065e020c204840513a617a4330843f0886145ca3984948a2f111c00f81b7091a16440d58a7f16d113b60cc843f002a02ac86881b70e3e0d521e5c409080a274c2f483230222110c326875f07961f6c46043cb857e0c8c00a81110036110c204840513a617a432683cf07fa0cbc04180f7033200847d38f891bfa1bd445688c528761b6c8448bde8647102420290a71515044615f832309da102420289d30bd206fc0cc8021002a0294330948b01b22a2c1e5937105363374198820f06aa1a7c08844ed86460afc00a80f7212206cc3309197125e13b472b82851ef90c8e15f8199088e10fc00a801f0366069c0df814306460e7429c831503a61b243304315888e23d447e83150e7a23fa191c199064623d4010826904da19141c388ff0e7a23f2191c43f002a02c400f844702860c8c0e9cc2b03a50c8e21f8447004214e41c3826c859b0084a2342bf83320c8c166864f057e194c7e485171af235ec5db8447087e005400f81b3034e06fc8738539028639cc7e88f190afe055447a451783320c8c32782cd0b720afc223801f1f4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d448343018812101c12c86b7013e1c1a12cc9a301ea2582121c0a5010a06644c0824303f70964295899f03f6066405280851302090c295899f02960afc223801f05d6051c17380f111bd0b9e35182cb029610fc20484070652435c173870713a2348c0a68cfc85d71a8c36f838d0e3509662038bbb057e1c7c052802104b21b7c12083a104d909664cf82bf014a1c6435181fa84870f2c35b86db013e45fc35086a30483267c0fdc0f512b902960428199087e10240108407014a09641758301066e0cfc0fd82410a5e14c41e586b7013e1914383835e8483008400a891b0fe6083a0fdc33f066e0c040ee82eb010a0afc0cc840906aa170434f88cb073a25744e388e70622277431f86450fce1ff417187d1048207ec44042418432101415b82430482269c02f848d08550e7615f8199066e0d5420485c10d3e0bac4658749043623121aac33f066e0c041758259014a0afc0cc8021002a083c1088355073a232c2c88660873b1d342048405214e14bc1d2839d136217b424c8fa686ab0cfc1808021002a084419b82eb04b202940cc843f06aa14bc29883a5079619141afd0f11e650d5620484050602005419f8021041e429c19b89c1137616644ae869503ba0bac15f81991196271c4ee86610fce123442788570b610d4e2049322867f06641758337057e029412c833f119606d44628199014a0bac19b82bf04b20cfc46581b50aa10cde18082bf0042005491985450657102434c860d0b810c06180832b06020bac12c80a5057e066419b874906aa0cfe0cc852f07460d4a19bc30105d6096405282bf03320cdc19f852f06a71a8c84783ca866f008419b433f83320bac465835f01490c061758259014a066420484070602169419f8353119614b435584b911ce41d4088c021022112e619f8353014a066417587490a2d0d4e0cc82eb067e029412c852f07961adc2988301057e1024203809f0e0e12e43a6895d06a6079449b817105350d4e1e5843f1e9e0d4c4b790f11dc912e64cc89b309d2136c46c88a3134912661f28f8887970f2c4db874313650f2e3a6874513910cfe1758259014a0afc0cc83cb0a5e1a5c24c84b9067e430c48f8745125112e635a82590812101c38382f1208112661e58697014a096429783010b4a0bac15f819907fe19f4699871b074a077a1ffc6970d6a1024203870722fe0cfc36f87ed03c63d3c1a989690e8a25ca1e5c3010796257c4c983ff15fe249a1ffc25903c60ffc30b8f5e87ff111c21f85eb25fe0cd429943cb86020bac12c80a5057e06643a583cb01ee1bd424c83ff12ad12660528335036a22da1ffc1e302e63d3a1e5c2eb03321d2c919891f066a2462180c2eb04b2029415f8199060210242978377273a0e764d7874d13750dde20484070d6a12e44d78745073a26fa180c2eb03320c044de87490e9626ec4d7898d066b101430b848d084d0c060cc82bf0b8a02143f942eb810a0afc0cc840905d60c042e485c50d3e1fca180c259014a02144be8301130614bc298897b12ee0cd448b90a107950cd6042897d0602260c15f80f7013e0bac12c80a50812101c1bb83a5066a1c1c0ef8d3486ef021405282590602260c29889770a5e25ec1e582eb010a0c044c180a504b214bc4bd83ff129e078c7a782bf0d2e1c6c36f896306ee1eea1ffc085057e06643518a2b0e36260436d874113090c0615f80f7010a0664314892d0602260439d8985014a00841ff838f02210ffe17580a5010a0afc1bbd01911690c0604282bf01ee066437a82eb04b202941809233122d0c060b98f4f1456078c4a742eb814a0084175801506024d5c1a8808512fa0afc07b8335129e1a54308898106ee2fe219ac3a3073e260c314892c86030214175897d03ba229412c80a5057e06641ff8405066a260c34680f70dea1bac31486271f3e35446aa892d060226043a3897b0a5a25dc30881f9122e17cc7d3849912fe18144ba44998b9a166430f85b1091a212c7d0878308b21264437461192fa07742048021002a10144a7820f216e42ac3f3897f109e17b42cc85b086030cd41758259088e10fc0108015060214cc34d91f32186083a180c08505d60964052852d12ee184443a8bf70602253a308c021002a18742a2d1f3041d0cd61758259014a0214297853112f625dc0428021002a0cd4272898120f24f2219ac085066a0f2e2728980866b185c4ba42eb84b2029404282bf0332102417583350a5e1a7c38d897b0b821b6c4c287410c1a260219ac085057e06643f9898301ee1bd42048fa70b821a64360898085d709640528085057e0664223843f08120bac1d287f320ce1984299848d12e90bae052808505d60cd41c58866866b260c0cc8021002a082485189810e76261432281fa85d70e4c4334259814a096404282eb0a8a260a175c085057e066417583350b8a25f460d86f301ed0cd60cc82bf05d60cd4a3c80850c2212e44be861d122e078c0f083ca8c3b18744ba461183320afc175833528f2021448e808503320afc37480f7101a18443f9897c8c2318a40f183cb925a0e7c4a742eb83320afca3c86e9010a008400a82eb079624743f993568797066415f808513021d1c4bd8975091a1982175c199057e51e4204837705d6066415f947900420054919935686ef008400a860d0c324d5a19bc39f178d09660528199057e) (ReplayFast.packedGroup 6 0x13844cc4365934a139c4cb433f8ee61d8c08b830186020cfc4d284eb13550c0646c88df09be235a08bc447080e110c20284cf020a045c2b342e3887e0cdc221849506020b8a1afc407080a045c26b435580be10b219fc4e309c226ca19ec4dd09b2236219bc301080a1d5a195c857131d0c563ae83038042005400d801f05d50c0630d88b685ff1b5c1da835906790bae3ef887885cf271c1de89bc85c70204a3942cd88121a1434686870b9226ea165c3b506b20fa2094c2ff02510b1635b868e857f114c98142a386de312212cc151181d090639e83c682130424941421b88d64a8a107c44b1c2907ee06c856483cb1a5c2a141df89422daa02dc46f00b506a600991c2834b0b2ca0f407180e24be20a3c02d273d04a617b93bc822309cc35e40f583be248448981e5121d03be10a8217128d02961e4832507020ff2042c0a5029604440d28129028e086c04284b504b102160cc8147010a0294094873f12be03d407788e081eb04440a3812912be02943638240810b02940888129010a253c07780f511a21b1c4bb41478252044435a80a50296021415f8199088e10fc01080150d2e0d540a3853503f61b1c890809f22fe1b7c850832b041e09bc0d4837707fe25220d4c8d109c225e20a3c35502221a5c35a80a50296111c21f8409002a101c00f81a9279a02ac178917f0e0e1b7c0a382439472398c0a78e3483f70d540948111014a052c223843f0a6a255c36380ef11b106a61aa81110d2e04a435a80a502960214223843f0812101c3b3852b03524f34178917f0e0e1b7c0a5801f088e050c2938337067e253407788ce834b04a404281fb034a253c4c18111014a052c15f81990812101c10d9479075641d434d87bc83f70444052814b057e111c21f86970db62a4c38c82f12799069608880a502960afc223843f034a1b1c29d81fb014a04a408881a50d8e257c120c0f5134106960d280a50296044410d82bf03f707ec07b421b888e10fc20383150a7507ee052837106be3dc20d2c0a502522384077895e825347cc088c2bf0332044412081290486232c10d88c2825309040fd8129059a0b2c3518a92825309040cc874903f6021420288cb0c7e1ff409485ed137a336c3fd4129848202940d2897102220664465801f0296111c0a38f190252242c0d488c4848307ec00f80a50296111c0d281470222021415f8199081210144c089630d5a0b14120898306ca03dc31f86870dd61bcc3a387fd12f60b8c48183db093e155c32289790e6e233433582190b8225f454885990e523efc7eb8855098e2132120c085130207ec04f8a930d460e320fdc01f014a052c22381a5028e0444042819905ce09040e9808503f60a8c4a789810332261439d830113050a8e0888199010a0b9c0fd82411302261439d849913050906052814b057e10fc00a821b015507ee0cc808505ce02940d281110a2e07ec3a1897306ae027c12082a30d823e9a151c409080e1c1c18186b91af626fc2f689c484830b340cc8743003e02940a58447034a051c1d081d283f7066428b808505ce07ec05241a5814a021415f8199034a0b9c1ca85170dbe0bac15182cd04810e560cc8085034a0b9c05282bf1302261439d89830dbe0bac15187c085cf0f2c75141a5810a0664204840720ea1b8c0d282e711962604285898285cf02940a582bf088e10fc00a801f0d4214d438f839101620e520d2c6e302220afc21f86610926123436c4111814a052c0428199087e008412181a51302260c39d8747130a25ec29681110dc61914134824d1766074a088c085034a0664121898313021cec088898485c7258c0a58447087e101c0948f091e2a0b9c1d541a58332090c052814b087e008400a88cb0a2e14b40d280b10c8a09bc126c28d1dc90696052814b0332090c46585170a5a1adc2dd8085013e1024203801b097206941ea8ee520ea16e432283b1050e32c432b87af05c609c4373824d11020adc7c18eb51cae3d0c0178c90849b006c00f8255049a40cc08d41a58972090c052814b010a0eac0d244b9814a052c0cc82431196145c29684b8834b02940a581990486232c28b852d010a005400d84430a5e195c3228dcd034a06a444886e68a5f14bc3a4896f067e2422297c971067e242a296c447003e051c2dc81428a2f239c3a48743139512e60a58447087e101c0e982e790be14ea121c0a502960afc0cc8447003e090c1c682cb0d460bac0a38a9309721d0c1e589730742074c173852b11c613a44d143a185961a8c549814b087e005405880ab07420cfc0d4890c89730b2c3518a93014a052c04282bf033210fc00a89850e8225ec24c80b107421c7c86b852b11a213a44bb4499810a066416586a3152626143a0897b003e02940a58447057e0bac0a38407080a074c173852b0b0e23444bb84cf09ba25e21d1c6b70db6027c8bf439d880e12ca1c6c085059a253c18084b512ee13a426d88d1114625e2180c199010a029404f8301130a1d044bd852b0f790c0636d86b722fe1a843de42cd8332101c3a182cd06020d521afc0a50296111c00f835f028e4c543714355857e1c7c052814b087e00541aa82bf0e3e02940a58447003e4a4a1afc14b087e00541aad1a903a50c06052814b088e10fc29a83010296111c00f82592046050c7728337067e253407a8966867f0d5c4a543379202)) (q (ReplayFast.packedGroup 6 0xc6415b8263128d005600d82eb124603dc04f80850812008400a840704e2043c10689b903c218a469a89c30e02091a05ad0df103102c605a80b101ee196c04240b58036021c2488405084e006a058c01b010e1014058849119ad02c6042865500360bac043849101ea03bc31280b10b9a10147df8f89022e3f2421580b508fe0b3c41290352076033c76640f581de03d40428409080e027c38086551af503d6077801b010a1ce407a82eb05020d4c1678245050603bc00d82eb03ba1894058831d059a21fc42987f705c6249c487838d12210b8e43889bd128a24cc17f826312d5091607780f506a60a0400d82eb06a202c40428739137624944c0893710e208c4122885b0712420c4b783b507d50b3e07782cf066e2492167c0850e720b3c141c97d0506245a167c219010a1ce415b831d12420bc49ad8728859b021439c82e7059a1b12140c5cd01de02c40428655022f02143b1808707ba006c2488443080a3efc7e48f890c9a116414e8e3681eb03bc04280f500360bac00a911681eb19547af40b18036021421f8021002a09c408b801f01de03dc175820d04da13b405882470716195407a424783323d0c13d8f4e83330a0453640ef8b9a006c07782eb06ed045e138801f021f006c175860f0331007e00d82470109006e0428307003e1dcc00d401f8812101408790ab022e17ac195801f0c620cf200fc10f022e17ac204840521560cac4c88307132a02144c986d5003e1dd41718974837b0a2c31e410f821e045c2f580850e7224644c889a70be6263c4c686410c7e25044ca8651078a0cf44c986d5037a49fa087c0850ee60b3c00dc771021e006a19bc2b713010c1e042875d0ec2007a08bc307010a16340438447080e110c2028337022d0d5e22c8c571cd10cde3ae833711162d0a183c085060e0d5c7e3865f1fad0d5e0428407080a133c1ab865f26de3efa1abc40526de3ee2183c085010e0d5c25f835f0ee206ec18388d286bf0d5c1af857513150d7e25f80851f0e262c3f28773059e043a1abc405080e4db21a9c0850caa3e22175c08709220baa07ad3330b8a03d21a7c491084d0cf620486a8863325fc1ab896c860701fc12e40ef81de17cc2f789c0842f1a7c10b42eb810e186c47b42178812085a050c087002a0e940508a9484831a444ee87810df906662e28353266503d607a8f5e822f111c22181170ac1006e4ba898b048226443a681990eee262c4c8874d0332027c204840709ca261c00d87e50d761c047be401b80360cda120c975059e26543a283bb05d606641a88765132609041b7836b113e24bc4a8908307da246418c83ee859f1d74042401f803e262a087c97513162654181801f93221f844c5840509ca261c08787e280370d4401080150036007c16792bb11de0da44a843378fc2262a181c74503321d944c982eb06a20dbc1b58359125e25444b283ed12320adc131894085d71d140cc87651326090444f90831136211c36a9025130e49f418c831b1232234c30c884484832fcc120853f0a8224141af898885c70b8c0dec0850e721a1c20484071136211c0de89870d4a12cc833850f0c4a1bea171c3bb0daa021439c8726837b136c2748702810f021c17182eb037a22da175c2eb010d06f62028087091a109c00a801b0852224445181bc842f18c494640ad8b563e9a043c0ad0332021c3b28302837b230c45c84db117502b60568217116a06f445e4217810e1a5c10b4335874a425210bc21711790bc634485ed0d89085e05688b5010e1d141d188c6837b1d3446140ad815a021c0de88b90d420054010801b003e0e742958879042e0bc417986a6842f008400f80150036085c04342f1815a021c0de88b90d4206641fe82f106622a4c4618741118d02b6056808685d7021c20385f4859f1a842038531097509164ae81e3137506f601080150036007c12281bd10f2021c36d86b70812101c04f86830d2e1f7a122c8c7048a0b3c45e81bd85c6230c0de84e9114d0b8e19a88b6859f0664043874111860b3c0f24245810e008400a801b003e1dbc3b4834e842f1dbc3b482ea81df26ec2f889b8810f231404282e3002a006c1b28083010e017c451833d01de1dc43b983370c2e294c2e58685072a2f1448f89af12ae25ec10b85ef03c609121cac2e3002a006c1b28083010e03bc30b8845117109161b5824481df03bc461433d85c6005400d8365010e021446082cb880a181432c8426848f101432d865d084d03be07782e306ca008400f8015003621e404188a309be22ea077c2e3002a006c1b28085010e10143ba848d19b6109c2f5860501de0cf445a80850e7223143439253110e1f4419082e3002a006c1b2808300be0ae445f88c1115e0e548399291115222cc0ee839f224503be17188ad118a1a1c042873906ca017c1909253110e22243e89083048e085c077897f13720b2c18f896d04c624d21cac3710e721a1c362888921061d8493d88c6871b098c17f8914870327f407b4377924a17b44904365810a1c8432f9473116d0cf617188ac866f1a6400a801b010e020c30985ca862b0ed48be82fe85c710142038085066e0b8c246858f0b12133c04287711186262426d84b5130d0c1e4c884e313110c0617b830704b90b8e0428337087e110c24a82e306020c5408b430186022bcc1b288d7067a23521b2c365067a) (ReplayFast.packedGroup 6 0x20b487988270f8e431c93c87a50786041c22c822904ee08d42d582c905820014669831107d60b0c5f042298892012408785cd24f20a742f5862505c6058c23c8dd9242e03540b4843d1e9e193437c815d0cc21d644f84149845205244328d4d1a9208b47a442298292028424b82e31eb605a41144149829209560508f8505c6058c7a181691efa1be416b815d1bca0354174414988b211fc41288170a7a173481a924902f2012493c829d05c605242728163242e11040a2843d0c9a0f5435b803301aa3d4400b8ec328263f4412a917b271908a61958f4e82930b8c0508169029200cc1958dec82930284171816908b211fc4129035249205e4a0988170a7a17340249279053a058c23c832b1aae37b47d3921701aa10f422089e51ea219347618149224e005c44883d520660954114432b88b211fc195882688934ffc72a8f42814303dc17181632426004c050924285c70b8c77e804f02e242e422882e31f6e14c2171c2e3009e42e42248dc3227a032c9c3444988b211fc4128817206a012492485e5238e05e425f90bb1bf50d9623983210549013e0328f150a6a150406a803301c23af47d1814f0892116423f8825102e40d43128f1508f201241b29279249214f42f28fcf053a05e42e684bf009d150606a803323863f4a29ac06505c637e21a9cdd90b5637fa032c06506a63daca2a8e9e80cb14d4032887d104e20b486387c721e615041a98f1b1de209dc2d582c9006208d40f58f0905760a740e6946e8a8301948e293ff06a6373a032c0650a6b116419f8efc81ff05bc873406580ca0d4c29880d5006603fc0ae8ebd1e1103fe74f920101fe3c5a299c4971b8501961a980650a62035401984591e3611fc75e88271e120cae863815d0df2368421c832a8a63373c24b8ef080cb47143278dfd00ca3d7a19ec33d090501c6148924304d6004c0d49213036a05bc96a404fa60a1cbc239864d0d6e3b9439a826f27b2013c00e801900e2046c9c6452f87262bc2296c0d520c514aea1d8f048a4f10ac505436580920d92291c57908750dee1bb8f4a83c7078c1bd451782c61762032c09108b2019423f42eb9d563ad41758dc28a173b34065918089d7171496d44e9888210f439a81930ad5139e8fd8dfa89cb1394a2a8f5a89cb125c6fc44e3a4b6120a270c6f9276e368226fc0d523011376a3c8fd489b34a7c7314447888e373a26bc64f1ce905b6280816c897b0a3c994416d82da17fa25dc501054912e622884b389f60a9224fc4510769126611882c0892f00ac98044958f0e1e9c07d443b8876462a0a4d249207605e414e814888eb05a475f444990e63b22223c1691bd9110e01d87b880230044928443f8c9e39ca21dd261090910a619d834722ca38d21bfc27305ae1bdc1bf440f88e60e92206c575219d0ba64f882e913bd10260bc829d21c908061dd850c802b005410040e7802a039a203c01508e9101600a8b8a87ff00548cc43d7802a0f5a03cc01500f1046600a811887df005474043ed802a48ba1f4c0150aa9069600a81a480e3005403843cb802a48a21e3c01523ad0f1600a864a877b005464e43bb802a1b721dac01524890e9600a84968747005482343a1802a438a1cfc01521b90e7600a84bc854b00542244023802a008a12fc3eb04be0a921a4c015051e194423b922f055a0d0413582690692076c11186830c9a140c0f04395802a012c23b922f055a1ebc09f826f0446193432883db0aba07821c6cb6124e90e2604d91eb0f210dde00a941486d314f477285cd0c990d9665e91c686bf21f42d5937286bb13dc8d3435388b20cfe19f847e869f0cec206433f904e20e430a433d8f6a209219bc6f70afe3b6c291432b90fa209c41288390a3e4f4428e43219be609b2164c5ab046a0b2218ec569105a4ac218cc4f30ae220ac28e4307894a374a11bc28d28990196015804308022094122882500ca205c358931682ff053c5214065812200ac02184590802209c4128829206a205c3c4903b24924c5c94a806504320f0c08382370f861fd43df885b0baa166c21d92b309ea05fa17fc4fb0b090bc61f282c085cf00a42bd82e685d700ac9fe42e78242218a171c043244221f2167d26109050b360af900e85971be431684d31c1508b601e845d005608b2164c62f000a0dac16042c78cde1432141c165068e4d12140c8330fb9091e97a8dba848b0b1c164877884831cfc3a18a8481ff12c44ea40fb81fe000c07d4217802a505437141e1802a31fa08bc5ab0f9621f2087c4590e61032601680c881eb43b46d940ef802a112ca3240c994720272058d00d1e85021667c87a524be49cc083808481430a749394087868e0594a43408587861f52010d43b1f3a08f411d8f4a803f0dac120401b84d241c48fb4015880a021c00d80150c2e0d3a00ac01f00360214165801b010e12440588405002a00847c08f8308b2443c23f8de5104a205c29e840f1d6a000406492571cad008601080850eea021c0dc833e804302c4010801b05d6248c4bf82b7128e1914058897f1386270400d82eb12460c840428739080a27143bb83bb01420dc41f5880f19b6220c92a89b88143021c0da88f8804302c400a89351382006c17589230642021439c82170eb21db43b589b9138a26c492a88892106008447c80a117da0d72010c97f0776021439c927b07de))) (q (q (ReplayFast.packedGroup 6 0x97c7124117801a39d408b82c305ce39ba161c04f26220b0a08bc479001a39d401c840b009e109c1c691d3022d0e36006804f1b6e389467e803522010dee25884e086af15c428c42d58b4a4e2212fccfb19fa4ddc6db414d88ee3ae208bce2b27fe388a087c00d08b2209440b82d51ce1013e0a6800d009e391a042c4af09562132027c04f24ca021408b8356810b47ec042804904be0534006837b140a15fc939810f104e20b47388e57053a17343d8883508e6193439289d71cc60a3c214826a86f7053400686511ced0d7e1478cc684bf097c1abc14d058700346db425f810a053400681171cde01240a6800d2722074208bc117081611dc90080cf228e48dc0a6804f0bd6003423c840b084e47047384117829a038e0068e24810b053400680e3010a045c6de411f88e6193208bc14d001a013c2f5847910fa209440b81171c5a0124939853d053a1734397811e822f00340a6887d08b22094410857b08ee451c900817910763a5a042c04f10fa20b43bf85ab0472038c4128817029a003408b925f0a7a1acc2e8808510fa209440b853d0b9e497c26086b3009249e43d283c3105a1dfc2d5823921e6209c3e390c708b208d413b8cd3059217ec1af82c1000a1afc37783eb0586199a08bc04f10fa20b43bf85ab0472038c0a6800d009e395c2d5887d104e431c41690f30f8e116411a827719a60b2408b82bb058217441db825e8567202417f8179097e42bc924423984721b0c2fd40e3829a003472b814d009e003473a823510fa16ac13b835f022e209c41686b10b9e431c3e390f30efe0b2431580050bf610e431182c30d161b0437f84c1095a038c201414d85664f7c1598027009e4ff40a6837b06ae0ddc7a4437b8566013c0a6802727fa11f47a542b3a1da0aca15bd29910f90ace1c683d523f60534159837b1e910ace31291fb009e01240a6887d24e6497c087882d053a0a7c15086b3098a17342e7877f106a0acc69d8f730ca211cc7bb864d0b021b04392874f0ea60f9c15b87f50bf6214434685b2856749cc8fd8377009e21f4416877f029a1e6c13c82b30ca23e947bd84bd0d8242c21eac14d1e860e348fd804f009205342f5847924e6043c14e85cd0f3609f43978f78871b05341ab838d1bbe47f4757438d889e053443e882510420e341f6837709e20f548fe8de087ab4e442218548871b05347554357829a3d0c0a682311ec10d36413832b9ffa450a0a6d0ed009e1164171802f201a00346e58bad029a09fc1958f84825f13d4097800328390cae7c5816d1df90c560068e2523f639c2176c4b5287a2942175c36b14650b76408815927523df2116c359062903ae0b68a3880bb431c41c86f91b4205749fb404f80ba013c7a18f890c9e0e347c5404f80ba1164075804f005e472413a822d05ba31ac9008fd70c9e3f62116c4591bfa193c635822c809f017422c8f5f0c9e013c7b040eb80ba03ac22c8eab05c700bca2b42dd88b2103202ec0eb001a1164712847700ba36dc23f945f2402451c4128e351ce205e441084f70a910b569b590ee84ab209c122c4b107a508b67b091c91bfd052622c802718d503ae0758f5f045a00bc0a48f8881d703ac116824504aa193c7c5425584aa13ec239858706ad09568fd878b1eb9091611694370f3508c613e879a845b03ac114c00d08b247ec23f8e71258a20920e8c3771ce1047e8288e9681d7047c0758f850f163d6a0a4c27524ad047e87680ea80eb01d4070833b17e903ae0068e57001a39bc00680eb1ce6003426b4107809240d440b80b908124922075c62500920244006845908f211fc93c8827104a0a7414f82a10f8e40d440b92490a7a17942e686b1020e047c7af8d070e5e3a5427184c70c42188c2ea885501d6216a08fc45908fe209440b853d0d6217342f2882d106a209c863804924f20a84006857b20b2130408f827702921bcc1e98cd31b8a12bc26d862305da1d3c44e872c8293003432a8e76823f15ec14e8e4f08e619543268e530e4a1bcc3a7875109b60ad41e940eb84ee21343fa82d50b5a08c400240a1804e1164771887d1b96209415992c680cb09f4728405d801a391c24b8e56809f00b4635400d809e42e402782e30a0211441f6800d009e0b8c22883a31d964bd46e1400d809e42e40068de5009e11441da92f51f0d003602782e302d6140422c804908fe209481a80b702f2050c06f800d102e179425f90bb09cd003622c804908fe209481a80b7102e1794083853d10521e244139279053e0a8420084970d620244014913f048a003408f859d03a1013e027878d00ba3b2402781630142137c02e84e51f090176050805d01aa01940b1918080bb0284032805d0f1a515475a93ff1b850176050806502c63edc673834d08823b0c7da81d50f1a515401b840b0552017401180eb1f6a339c1e894010a16345c10985b5040a1a0c16e914881430284171878d1d9202841718149045217ac3c68163286203542e2826513da057423a422985c61e34175414981420b8c3c6814928623b3c171816301aa50c43c68ecd02d23afc37c815d13e2195438f414982920b8c3c680a10a663ad20a4c2e30f1a3aac050c149089209540a480490142043c2e69279053a1e940bc85eb0c4a0b8c0b184790452139490b80d5087a193433087630ec2071a114c049021e174492f86b310fa) (ReplayFast.packedGroup 6 0x91e1f2837e842f00c416b81110f5603f20b6c2952661047e227850107d903260ae83e50dee2fec403837e8143047c06492150c9e05c405040c9862a0324006816d1d0d07660ab8e3882db032400682470192003408f8d011a064ddc1b48e28823f047c140412fa1f20a3c9cc411f823e0324006812f1cb605d475b412f889e032408f812f02da0ed400682c302eb0ab40ba8a6682db113c0068e291c9636ec015864f076a3a247438ff908be1e1440b8c390b9a05ae23b82ad0c9a194410b83bd07b6224a097c11f019242e4006840b1c52193c23b844f072a0ab41478651097a0d040ec83bd20fa193208fc44f019200340b58e5b076a3e4c097811f25ea379a097c00d02d6113c0648e5b076a3e4c7a380491e02471c3d087892172193c097416b88c2113c064800d058e0e8c0b682791c223dbc743802b046605ac03b817928561c8a13cc00d04f205ac14890e90e4605e440d924884f3392c6dd802b046648748d2919082db113c1d1800d04f2113c00692171c96113c90b800d02ce14043868e8d009205b47d082730c9e3a2411a82f120a2205c3ec42c7889e03241738389076a00340b8838d1c223dbc015823323221e1481a82c6871b0324227838902e2012423092130026490c14e881b01710e260068e3904460ed474342e7819242e40068e3904460ddc74342799d0e047e0198f988193102c1738281023e0c5406483890a02059c761870d09aa4c44280800d071a09e40b68fa0871b0034227840b084e3f1c7e48fcd09861b046108c9f0c724bfc29d4389871200347638315001a3f1c1118f1281930e240068ec70502047c18a800d019209d413c8f6f1f4205b43d98ef481930034064816d1f420e34a2484c31f8d0e363c8802d24d9088e0248222819300347e393a50f2203221c4d1fd05cd0c561bb828085cf00347c1800d1bee010c8f1800d062a0b9c0068315050237742278dc7076a38441b4d06920b20a748f443498232135218ac281089e003497a83b51f8d0b9e8e98ddc85bb064c43b42c7a0760a749218013242503e607080f88587371c97a8ee08503193c05042239036471a097c00d1f2a401c6f340a18142047e0068f82814300347e2800d1f9202840068281044635a46b2812f1eb209d411a830b0f321e44879877f106a40d440b903b0bca14f482c829d05420a7c26084c50b9a173c7e3811f0ca21c947e686c128960b042fd868d0dda0f9c804412f801a0b1c0069069197230ec14e833b1e2640ec0aa879f1ffa1ec409742818142003416e8f59046a0b0c7d08273050219447e642c3858600cc07f42dd8816109c0068037242a418c32880ff1f9a3e840d986c10dee0f9464290d5190d0b1e7d0827902be0e22161c00d01fe00940099243053a40ec3d087891ff237da15bd11b1eb102860068fc9001a3b1c15b86510c4a0284006840b084e0b0c8e78df72402033c875859714a90b0e13a8f58856f00348e98ec6850b4b9433f850d0cde171a141c6e319710a061f286f70afa1b0417882810ea9038e11a815d05e20f94400837e814302840718ece81d70eec163871c81c703ac050c0e301420a0c73a8873019a11347b58fdd046e096c5018de31f150a0e0068fca84bf48448cf414d9bae3df20a0c14d04be384a071c0e30281097e0a68de7046a3772071c0e314cd08c60118229894a03b2071c40b0532038a0a0c6530445005e00b814084470034736414da8763e5411d8f46829350ec288411787da101c28a40a181423b3c075c00d0ca63b1a050c27101d6194c0508e7481d709c4006840b1cda3f2c071c45307da11dc15693eb14ce1edc1ef8349198e0064111866f0cd614343d7855d0c99028622680cd1fd9019674586511d19013e142827d1ef9003622c800d0f1220a423f400d9936038c6f281171bda038c0278dff001a11640ac8064809f0284006804f235603ac6c7411781c6379407580a1001a013c1439071053a440c81d40eb8142038c006804f04fa123c6ff40a181c602846ff81171bc9028607180a1001a013c22c844f1b86339467083ed09fe13f42808dd31b9e33346f28ded01d6054c72840eb84f2474c6e040a182920534075800d01423e120a6c0e302990526071800d009e03ac764814923a63f4a075c00d02b603aa0a4cf85029237e2075c0e301d605360a68df881d7221400640e3801a03ac11480e323f60b747c3422981d600340718eb502b628e40ac8f850a020a0c7be40e381c6045e118800c821f1bd46c540eb975a0032071c00d009e038c43e88271ffa03ac939829d20e209c485e40eb9afe00e402793771d9d038e071804f091e03ac006804f175a056408740eb801a03ac5d6410fa3a63afa071c00d021e045c071414d856e003208bc48f009d043e15b8fd281c700348fe82b71d9102ce3278e2a801b003411480b2801b0034059887d104a205c071921d021d0036027800d04bd02ce027800d08f2045c024814d0c4a11548fd80b31d1e11cc43e9279104a0a7473f911d0746205c1b440b3822e05349858825102e14f42e6903520760a7423c800d0c4a1154059804f062a11cc08f83a50e6a39fc88e83a307c505360068e6f022e4c2c412903520760a74027800d20d239d208bc00d1cde003423c81170c4a1164027825f00864e4422a92b1104a038c7388817187217341d1814c84bf)) (q (ReplayFast.packedGroup 6 0x103c148864f06ca50a412d8013242606d40d9819b0ca2055c0388559096a10c45f88be317862f9c5ed8745288a09cc7d5407186f201c20abd43b1bd208ec295814d1f1a055c19b8eba83cf05ac00d8453244611bc328864f01d60a14148933682d7193c328801b08a6488c283815502d607467648f851f9e3f540c7c03d0a4505ae0b58e551da20a3c75a416b9fbe3e9c7c480c91fad0556533801a82933b2418c8eca81330f6c93b401b8132006c7ac4099803639b400d80e3013209d47c140999bee3e0c119802f013237da08fc509244502668ed80988167015c8ec40218f2a1e248c8401b8142006c7ab801b1c8e193c00d80e31bb2006c7af80b3265a038c12d8021023e0ddc1bf411f9ebe116c23f8825206a0e8477783f51d4d00867af844f07da0ddc27886511e863d747b1943b08b60f0a00dc0e30142006c0108df4811b02840718df48043006c0718db70c9e02cc00d80e3004202341bb8deb05ce3722010c0b3265a006c22780e307da0ddc2788021011b116c1718de4804337ac6e88e1d22360a7489581792169006e01083150c9e047c22d80b3265a008401580e300360524046412fa00648d2046ce2525d638d200dc02101c6052404680b300ae11bc138865101c6096c13f8e7702d604bc15687af0e2e4ca431f8dcd0036069c34c82fc811b038c0598021023e113c1f681491ce6096c278845b1cae194473b808d0af220b441290f30efe208415d829d031d047e01081d101650086327802081eb048443040218042028407a845b05c63e0207ac0210166028407a811f06ee3b5c38a8f8e823f3e440f38ed881eb113c05083ed023e0ddc2788f211f1e3fcc185911b23c61e4414e803b2062473480e40218166008407a864f08b605541718e551d690556996815483cf00f48f1415583ce116c0159135219e1e443288579206a3bb41fa8f3e81eb02cc010837701ea44d40aa8ffd08ba209c328914b1dd5008605980e30c9e096c010845b089e0fb427883bd04760b8c3288f8d078711fc2bc882d104a0ab43bf8821031d0ef6327815503cf09d47c441558056372a010c0b306ee008407ac2751f0d0086059864f06ee00847eb802b226a03d48f087990f2a169400487cd0efe1e240f393e9023a12f416980b301c6189401c864f04b6486402b844f02d651343d785cd0bce069c870923d0bf103d68ef91e08167038c059815501ea377a0aac0b31eb602cc7238155016602847ab4155816605543278f5f1e860e8638a8eaa86ff3d2c38a8eb082ab02cc1bf864f14d211bc01082ad02a90dfe24188271ffa45744128821105a1dfc22d857109e6193c32882ad01c6096c7af912b030a3bbc77d943b031d055602b912b23b205e40aa8ef68167038c1d08df901660dfc22d82e307423e121bfc0b307420dfc01e91e31f090dfe1bf83a11d9229a47e743b38ca2165a1d0d0ed01650d062af841c82ab055427a8092816739bc21f83410742120c4128821105a1dfc279857108b6038c2f5837f0166096c11d86511cee0ab40c7c65100ae11bc940912b1b9a063c0bc81a70c6e152c5ee873f18050e86059837f14d239c2059c341074202cc1d0803d0ca2193c7308e9b075b15fc21d43a19caa1944717857f090a20a43c493ec872705749ed434181c636da0c7c53f08ee030c80e8dcd02f2063c0d3854b03c22f74326874306810e2622e92b124c2464a167c2cf23250dfe0508fbb014243b47354369807a0b3c82540e3a3fa038a1afc55f0c990d3e229829921ce488c23782850c7a0eec1c9850d09421074320826a862b028473542b788ba30b2071d1c501c50a3e76580c91d7d038e147831501c64cb415b92e11eb239b47898f831f8e3c7c13a9158856f0c54071932d051e487c23783891f423d647368fc91e263f347c1827f005e054c1f282351b2e0272071c0e3051e0c5490f8e6d1f923f143288fcd0afa3e0c15b829d06be170c78940e3851e0c5490f86511f423d647e48f831f8a09fc0718fcc851f0d3c147836925c238947558eb51d96116c1714369851e0c541a7932d08de0da41c48eab1d7e3a7c7688c7307590da6712828f862a0d3c9968369051e4b8422e837f07423bc427b817d21690e8622e837f24e209d477e8d0526950a3e970932d1ce238d42ba84f702fa121441388250f6240d490191c7053a001c1478395916204c21b4c31508de0d3c90f8368871b13dc0be914c871301b41d0436986d20ddc13f845d06fe208c710437f9f0e0b8c7ae436984fe391c7398e631cae08d40e88575090a20b487983a105e201b473b434f86d20d3c7648eab1d6a15ec8a0830a869f0da41bf845d07120e3422e83951de215ec985815515c6209c4128e510002000c3d8903504e238241a791ae872b00bc865941d06163bf21c6c45d07124c2c412835f167240d414e817925f50dfe1b4827f06fe3b247558ebf076615ec8a0437f88ba0dfc1c4cf5b05c63e121bfd0cb0132026c017815f1e9d0da61b48315243e11bc328837f00a205947128e471cae39cc7378e7708ba08d4360931b105a1dfc2fc85cd0bfe2ce40ef841c86ff389473782c71c690da618a921f0ca2391c72b8e731cde09fc73180e31ced0d062e685f8862b02847dc80a11cd63b147ab8f8105cf117417142c788ba0cfa161c45b08ba3b5a140c82710720d5a13cc68d1025) (q (ReplayFast.packedGroup 6 0x92c830908d05fa488c03980f11efa3eac3ff89f113de19140d1407988de0be418481db05ca09744014071802a18cc00985bf00e20b940fb8207278a0bdc179807901ba072c0e092230a9e065a03cc05704620fb2038c711002a18c431986350ca2004c31282fd244601cc0388f7d13c6276c15c82a321462762039c6e5267900960718fcc802b00940288013006a194419b8073002a01e40bb810903e2008c09a8cb88213004c18a802480f3014409c82e50cd60c540f88be503e2014409c8a21266e19c423781db034a25540aa80a5079a051200ac01300a200d431d81f903ea0054911808300f2042409e8137074607b20d1c73b13e505561208360827f0144237863f073a107209cc035049e0ca404140738616009600980250c6e488c039835b02ed01ce0aa8b81066e009431b92230ca218e4009846f0776421494481a317f2418403981390e22278c4f7874313e504e619b865102aa4184012846f0c6e0eec91180130e3a19bc1d181390382419480b9368827304fc65c40739f5601cc4f189df06ce276a099c7a91f410096328815517f2418419b801306d205dc170813912aa04cc09a92230482228431d8025064e07f410f825c804b3eac7c6836b07e200940ba436b9432285c51243698ca205545fc9061066e004c1b0895504810d867d5807306c2278c4f881f906d6277a1b0cfab00e6278c4f8836f13b50b8665c8012804b0db46df8e9b1c5e00945224155802611bc0aa8fef08620b8420c435b827232e2199c62506650d6664082b5187904de31d8015026e488a1a7c0a519710cde23782fd00260cdc1a0c07f067b0b847bf4281867a321c9d98280867b0ad41408743187d0cde17e8013062b00d48f3430b802600d40ba428f80ae11bc1478dcc85fb004c173d1d301b90b8e5b68b4516bd086610c91d085c319048344241a65e0904a128a4a859f070c81781ca858f11bc0ed809f038209fc05282730d050a8e4f089ef13e2481c4f1429988de037402b91b9051f1904251428587b60782140cc41056a322213fc46f0992140c20e863f0ad509d68e980128117079c04542738a0a4d8a0d1c46f0c7e068c20e426d88de18fc1a0426b94b61cec52f423f93e22e5c4f541ed8b2e071a0f3cc1f272a332c39f8c8c83b71aec9a1408b81163eaa0ecc25d043a41a20e8d3cb265d06a615791b6831f28c44fa835906d628ba0bac1d5051608420a4c1491f41055e186843100b50556145801282933ca40ec8e84828714240a140f186c22ccc5958b2c81d73cf470f915d1d3101ce0ac815d1d2501c603880730546316c1ad8c6881c739dc7ed93391fa9022e04580e318c60d9c64740e386ea0dbc62c408b982230a41b58c1880e30f74a34807280372ebc2ee40138142004c0388fb88027193c00d801308de038c0e8801b0292004e327807101c637dc0388f59003603ac14c807101c60504078808b01fe004c015826d06763b1c8c887870f623c4c8b28fc4811703c402b801b01d6194414c807101c6050412d845324460f7c15687af0026076c13590e7069e022c29783850aba153c2e3869905fa3f32078c01b02d203ae0388f59003601c40788fa101c6050412d8453244611bc14883210032004c0d49213036603ac20784310832190413583e305e60b845e18bdb06ce2f3a078c07102aa006c22992230a0e3f1c0b180e30282484c0099243053a00ac763803d08c646443ce80b880e3193c0ab80a1003601c41bb81751ece116c0718ddb1e8a50ec0788ead031e3bcc0be802900ed063e0b885010e1a3db4014857914de12120bac157003601c407180a11bea19441bb81751f7a3e04762818f1f85055e32780e3003601c4237815703a30a6411f800f0026490c0b5c64126cd055e00d80710293114c911912505220c840098171242503c600d817500e3193c03880e31bb2052403880f11ebd052600d8b9901c605240388dd88293193c0388f5f02aa03c67a18eab011b00a4522407181c602840788df501e2006c038808d0c9e114c1d1865101c6028412d842b1f762e640b781490476395458f81511d4103c607880e31bf2038c00d808d01e2114c1d181571b9e0b1c6e140f18c9e006c03880f102ae03fc0098f851d9200f48c987851482490a0abc01b173201c2079c431082903c6015801b08a6023423982a509e20e8c0388651053203c40a4823b1e763b4475a8e9f0afe10ec50281510012209c41488390f8e1e2428d851d27d21ba407993370b4a07b20a4cf891d9a3f7c01e83ac81e3038c00d808d08a611cc152805709461904895855b08621772046c0e3011a37e4071801b00e202341a88dfb1732370c223815106790236050808d1f76193c046802b003601c40508f81173205ac1678ec4811b006c0388651011a2e640e8408d803601c432884532446193c0158b9902ae023452282cf1fad023614c8ed11d9a15fc24288290f124fa407886e9011a4cda078cecb029203c40f341579f0e3ad41b48f88811b05a4142407180e20234327801b02aa01c407180a10056055c7608fb3148a3df20f3c2810905055e12d815682d73b5c7c78a451fe5055e2158f81046609cc509407181c6006c327825b00e237b421882911bca37f41398235178503ae2299223050a114c911846f05224cdc32880ea80e3006c229922309e2038c0b5815503ce) (ReplayFast.packedGroup 6 0x374c0de401580260054145801c80b3037451d8a4714ba481c52d401d802600049968ccd003a113c8b8846f0c7a027c7f5401d860a007200ac0130516004c2df800122e2005418282fb025d005600a80130b7e00049969171003a127491a8000803b19cc1f18cb8802b004c000940d0b7e45c423784310a4a0f1a000c013000200d400a829500ca4d34054865108de01440ed917100f212d4076805901c60424819830d01020634266849b082e00748f783030422425c1cb82c6821311bc39a819302121a0c26493d682131c141a28272810300d414a934d015211bc02881db22e240cc186818d099a126c20b801d23de03a4108807f0d060704382815680f3004c00a800100ca00d414a934d01521944237805103b601e404083f320664ba42cb810900a200d40f8839702320ffc20b807f0385020632885970101038e16f87130d5502060099171002a0004237805103b6019403c8081006a0a549a6816501c60b7c0f88509034a0d0c0c3814481c7059401a8295269a08441d883a7003a1c4c1a1814303064ba2040c0e300f2004c000803508de014408481f10046503c20b8081096a2052084c013000200d4032817481c70004009803500ca194404bc87502e901e60098001006a005488b8065800218cc00a80650026501c237805103b604e2032c013002a18cc32885bf0002025c36680790b2e1944071813f00260a5432890eb03e607fc318835102120ebc0d9806481c7004c14a899b01c501e632885970026005414a8633000218c403c81ff03e60ea4084d2230dca042203cc013002a18cc32880010b7e025c366803500a245c42df8079026a12d41e5811f21b6048c40a4135852a3eba092c46f00a2076c02d90330111025e82b8059849e0b6c1fb81250671006e7e8904f1fad00060098015052a45c40008135003618f404f87130e0a0164237815480b3004c14a863d0e0a1c4c04f917105f204f4341401b8026005409a8059017a006a02cc137003711bc0099171002a0a5409a84530666000402c80970c6e1944147843101ba016c292825d0036082c7f784cd0aa60b7c09382c70d06055e1c58272812f0a54264936904ba025a09bc013002a0a5416d86370752447c09a928905ea05b4832865101da0164000917108de06d40cf8431096a09fc20c86ab20ea19041208f8d139e291c15a8a28826b10c400980010c660ccc2378525027101660008013002a0a548b8846f00b204d431e809f0e261c1409b8155827a1a0c18481db04ba003c88b413d8a06488a09bc09f08de0be416d868325121324281813704fd04d6009800100b20ccc09e846f026a10c42924135802603cc16e8134827b0be409cd22301e7140c25b40bd865a05b202cc013002a0a5402c865101da114c19980012252110431b80bd01ba0b7409a83f701e504d62378baf026a158c09bc26d0ac104d6266815681e7004c14a83510c4a0c3c0b682db15f24a2413684310342297452b8279148d03b643a8bf9041502f68d9864528cd016600a801300020ccc02c91290e66374c264846f20d219240794059a25211042378561099231d200dc4e90862006a012c387197100063288597002600546b980590026005414a80010ca211bc19980250c7a1c141cc86af017a082a012c631002a0ccc02c80252432015c23783f728b6069c0b5912a817b0cb4001406594fa28fc05e83c0804b037400980150002194402c85bf140203b423783f3026a0784012823f00ca02f209ac059002a004c1c28cb880b30ecc00980151ae603b402c8651004903b60098c3b002901660098015052a0004076863d013e1c14911850d0cee12842188058821710dc9e594230e9a2a1a02cc5dd001e4a2402c8fef05b62e0460540ed8c6203b2078c87521463eba076c013002a474c0098d7301ba10c4075ca5d14aa1d2c52340018c6e000204bc44123de14a4253407390ea42fc105406580ca28e43674065812e15fc2bc908102c1000600980150002266c00989550ca2165c0098015052a1944000887508de027c16d80030c663fbc0ed845300ca0b9c03940978fd228e472040738216072a032c09f08de019414c945a80cb03740e88024800318cc0098015052a082c000832d03b100060098633002a0a54105865107620ea419d86e3000211bc04f80130c66005414a820b0ca20ea4371807300072e04180825d204208743264001802a05940a5865117f208ac22986250ada0a3c0da824100ca12144138ffd0f62025c000800301d63ce477490111c36304c749406580ca3cc470b900b18263b9a039c0150c66114c00982950762082c0b291d300e503ae07591af08b637547968e40812f3ff43d880971d264594720407381ba434a00ac013002a0a5c2299223242a058c0398ce680e33e847be8fab0b020d646114015802a01c407680130b7e014499d82e5006a45c4319807902ee18d4328846f01e207cc09a8081067904d616783650b2d0426237805103b600d48c68023060e488a076c071002a03b4084411f879608a491140ed802601442df82e505ee080c0fb83cb01da11bc02881db002616bc16840ed81da19ec5f2410980e2004c01a8015021211bc1a041098c6a3ebc00940f18026038e01a8fae80f311bc02881db231a047a038c013002a16fc8b8809f0ca218d4319863100f2047c0bb871100e2))))) (q (q (q (ReplayFast.packedGroup 6 0x5d2032d07908562e0406e927714b6291c52f87431f850166009801f222a004c8e98013003e189405080010022000c31c8315007310ac06e8a0b00fe291a00fc6250142000400886310005004601c8d84800719440098003037a0204001c001084e18cc00180130002004400f80350c7602a422080970142113c032824f00b23f0c08f86b70e6a40cc98f405988e6069c0df912d04ce0b7431f8733213a01642d180a50d05019601a8fef0646151a001c013000606f4001801100e20192001c013000210bc00f905d00220284220863300e618ec0c880bd236606fc00140738c66114c000842f003e417400981dd0142189406e8a5b14ae04fc34486450c7e28a40398a5880e3000400980a11ac6045a032c0010856019200fc651002602240de8013011602840008089003e004431d824f006a41a40ba86410556168c03882e501c728f46b180590d05029625a80e2812f00d404b408b8026022418a801e811318cc040c013002211cc00080a1054a358c0794059849e0924974946d21ea40cc26580e90235007e00991d3000210ac009805900ca0afc06e801f0516286a00fc0110026000452e8a4708e6077405086250102007c3228a29056a3e02040c8750272296c322874914520ad47c64065802211cc009863300ca418c90a82a5036a066c9c580f280cb18cc00985bf0b6e000400881dd0142189403240598026000400884730142016415f80dd0a4e291c52e807f0c763f0c15280eb0e7e153452f407f94ae082c50d88750572296c2f98f9080b3004431983a30c6a004c03f805903ee0d9202cc0130b7e4524009800103ba0284312895500b101fe31980130b7e16dc000801103ba0284312807f040e03fc032407f8c6a18cc00985bf0b6e000400881dd014218941d8816f00cb0164162839e80231944009828b002100561e4886c8023004422780a100023f0c00a80650c7a092c0008427025d0196009844f0c7a06fc0328079889e32e483482ab0c8e47941524065802616fc2db844f000202840b980790a710056000801100260054032842705060284000844f002618f47c08fc30b7e16dc60a82810c8e0a9403ccd6320050196227801300ca18f2008c015002614b40084065806a03c2026cfbb02ba3e7a008c011002a004c0328283009901ce2f68218809b004c01a804d069e05d2026c0a10002004c01a8fc3009a0902032c013050602840098001002a00447e1803500ca06fc8f3807f02ea21d403c4065802a004c01a8011009a0192038c66b0cd200d497481d502ea039c16f8be480cb165c87581e6809b025c009401180260a0c05080010022415c7e18427023d004600982830002109c31a80130002415c050801103fe01340df90eb01023f0a026c04d1f3e01cc1b98135036a0b8a026c3b1036a04d47e14011814200040098d63002a415c2df85b7006a019403881b3034e06fc0dc8325014a004404492c32746013411283f3165e01cc0a48e0f0af20202039ce8307e20422038c00120ae02847e185970269019601a8209003202240dc81ad0762022a00ac013002a01cc038806480e7004c0b8921480e3004c2df85b700020054215844f03ba028431291d300b21adc801839e80b3037409f88751402007a00ac0010856005437182e0802b01c402c80730026005415f8001014204fc09b8003a626000c19683250415000e16c800303521ae45f58d90827f047c063cfe91d0638347fd8f8d0e2a3b72038c0590026005415f80dd034e01c405e829505dd02f61e786b708ee19140638537065a3fba038c0590026005415f81bf00e60004050807104e20a540848079a1d60202038c0590026005415f81a701ba01cc038906104163fbc19282b107f901c60d380dd08ee004c00080a1017a000c7f7901d0c822fac7df405980e6004c00a82bf00020284312807900e21b8c02c813f04e20a5452e8a5b148e1d24084413f855e11dc32280c3251242a47f7407180f2004c0398015057e00040508071026f09c414a811f021101c60508001002a01c403c8073262604fc03c8137002504fe09c8a5d14b6047c5238a1b063e149a09ecdf51f7e08f47c04139864e000a084cfe91fe23a0c7fb81091f55022e2cb90eb011501ce000842f10ea004c00a8001014201e409c86e300e60a543af818f1f3d04e603c8013002a00040ee862502720cc450086850cda03b414a906113a64dc42f48a570a4e28a410a935f14b104e603c801310ea04de0ee8625003f29745198a5f148e1b5439f801e80e721d4039820b0cd62e0439b410982be116c72840798026005415f82e680e332b46418fc30e7e32ba00ac0130212418c90a81b30026042466c8297006e02840008fc3002a10ac09a86450dc601e407f8070826b068404093952029042605080011f860054215863305fa0424097c11f13f60e7a08fc26b14b9042617e8633002a000421586250212190c32286e300b20a14062410985fa02840008fc3002a0902040cca7194a1cec6514079a1d6329463683631845005600988752146452431a80130b7e1b341878a0110ea000421580a10c4a474c06e801514ba291c519835107521a44371881314bd005606e8a5d148e0bac7cf40018c9e004c00a8035231a0002032c44f037900762ba8f86800311bc00a805103b6004c000844f22e23fac91184ff09fa) (ReplayFast.packedGroup 6 0x40d4818804d1f72487c05b8fc90e7208d42d580e3205a04dc16080050c5e073c3118fa1062208b434880bb0dfe3c4c51c84f8809b39b4017800301ee305c3c88817206a1e6440290f30ad23b1c6b48d65207601242309249053a0a8414f8179009a17ac32a8fcd00ba02ec7898f1f02f6161c85d84bf0822031c394885b0fea0f9c24c40c78c5e18ac37486eb0de210e4310939b0baa12a442a884d01ca1fc202ec0031f421c2c37a83e5067618bc0f182c0809b02dc40490591f8d002e005804b00ba035487c400b80ba035401991c300ba013406a800b1d66031c00f400b81fa3b2407b800b00ba013406a803302ea108c82286071efe11b408b417581fa3aac764805d01ee035401981931d9903f6026921f01ee002c22e805d01aa00cc07e8fd108fe209c41690c70f8e43cc75e801f1f4604dc7ad40fd81ee002c22e805d01aa00cc75e801f0b8a11fc4138839218e12d407e8fa71e9e12c42d58a6481fb15ec1bd404d80ba035401991c301fa017406a817501ee017400580fd009a069c764857b01aa00cc75e8ebf02ba1be40d94117822e3b2a026c0d5009a05d67598174809b117406a80331d7a00347ab8fbb01ee03547cf804d0df20b5c1748163067e3c420bac253222a452430793c5264d03f600580fd001a3eea07ec05d01aa00cc8e1805d01aa03f4005805d01ee03540198174832702a475e8ebe82eb00347df8f571d7a02a47cf40fd9d66007a07dc1df244501768fe800b00ba39bc001819301ed017600580fb1c4a11740068e6b0006487c73a80b71ce650f419f930b1c6a209c8b788390f621f1c02e8e71231e398c1ab814b07f210a461d86e9075613b472f81a11c8d03ee876800b8016035401991c3001603540198fc5037212d42588ebd1f8a3f2c06a8fa104f61be407d8f5904a605d207dc15d0df200c416b80fb1b4210e428f8655107e3f34402824681f721a44358d93209a03f407d92a50a42038408e8fc70ada49ac78941b9801603540198ebd1f923f147e5800b01aa3e84054801f1eb102a613d82d7046a16ac0544175a22a339c14485bd0626309a0afd36921b645da00fcce71f6a46041e8816307c619ac33c85c1003d002e0018e6d1f8a002c7e5827d033502de001866080173f3432a91fd00063f247368fc51f9a3f2c13e800b016e3e848b6904f0f223f1c818916f1e26459419d8866816f09f47e2815f0df2023c04d843902e9002e7e58ec71cda3d6481692752236038c21a84390f220a74004800b039a09bc81a903104d202dc19d829b02f2021c9058f12836b2fdc8f98bf920ae1c220d9c2cb09a610e476d847a835316ac8ca41a784e209ec13b91f11d51020600680811ead0696766900d1d55068e22e85810235051e0ad86f322da051c3cb8439278502ee0b993a90176118c7e340bb8a0202ec87b419b8afa051c21c92b48307487c0b3818926a240fc2808587030645e436f93e10ac502ee0bc8347033602ea0d0c2d3046a00120cdc29d077d065ea2c8ec4832709f4a2c8ec8831f0fdc1f9830c830f0a7497d41118b56044411a82170f8a1f1c40b885d0bca136c2fd4165831205940e3418389f6062481f932b22f24e820bace650f2d05b6230810682d702247c141619bca116c5638eb482af1e3412c8efc82ab219475a4125805a324203dd2e9024901ae0e381c50b9601ac819807b22f5052613b827d1c8d02d602480b520a1051657787912359050e1298a72827f413c7e9411780663af443981171d7d04f6237936482730e247af413784f60b2209ac621076e0a7c83d85da825f16ac97e904a82534bdc1199172823f48dc0f4411b869a120208bc6f902ba0c62087d21d103e1e3c7f34109847a476c2d0410184be144a07fc15f1c620b32079c32b103103c686d802281df144c3d692a481db00fc02083b7180103a60748fd681d745a496f40e98b563d72073d141229d038e13e82350f91031e06a80bd884640e2054d3890f9e0012052c0fd0f5a147a050c46f012f01b4152408ba5a6453a044c00d1f0102062c082b680ff11dca2d407984f6043a039c3a306c901c627d80ee80cb415c076405988da04a201cc45905850006000872e804b1ce4a3c401f806e2852009c1bf02010046129803520664b0a001c64f0003194400980390002418c0d992148003000c00980010c4a0284038400384ea189405080010022000c0098039004a00d400f80730142004c00086250022000c01c8025003e00d41cc8174804b037409e8527004a418201cc0590072114c2398625014200040088003074a0ddc0098037003e48543408174807301641bb8625014200040088003003e016401c8013006a01cc009862501420004008803523ce1c4c03283050cea038a032c63708e60a9428180130c4a02840008011006a18e438287130d06075c37082108073016400f86250142000400880030026474c21580dd148e031c31c86370072019483c8a5a80cb1d343a18a5507d2297a02cc0130c4a0284000801100060194009801f00b2189405080010022000c01b80ff00e5016605080010026016431280718022000c032c71700f1016600991d30c4a028400080110006016400f801300ca00d40388073997223740ba40718c4a02840008011000601c4009805903e21b82038c625014200040088003002601640328035003e)) (q (ReplayFast.packedGroup 6 0x16432a859701fe23942ef85eb001a032c53b903d0c2e186c53a8a79141a1a2411980e280bb015c01b81d501e203f202cc0d5011202ec02e8fb5053a4b7c02e8fb505560aa400e80dd2802075414480890bbe00dc0368ec91a2e0164a35830d0426209c1289115218e0b5475f405d81ba002600e805d005608cc32a8f3b003a08cc015806d04ee3b246888d151da215eca3586f3087644cc4138009007e01041f083e7218e1f1c1e981eb0ef618b42d386230109017602e8f5a81bb022423680570bbe04f4156835f0f5d022606a849f021a037400680891c4e219473d4089821a007400680891d8a00f41c4927922d23d5a044c01d001a3b5401e845d08fe49e4414829d0f12464c044410da70a03740068e7b00da007400680dd021a09c413b915b1c91043600680dd021a1954741410d80da0954a3540ff88f2195487540dd812a035600e800d00da0354735802704fa03fc06e93ab1d8903fe013800d02250376036801d001a0354735914f1ffa209c006946b22963eec9c08fc281ab037400e806d01fe0434712803d01aa49e414e846f0bbe19540ea8f5481ab00f4236845d08fe49e4416829d0bbe43cc41a90711cfe19541388e6301aa39da086c06d003a03fc8a78ffd104e4b8c8a586551da1038e11780e281ff03fc2ef801d01ba01b46d8847114d239c432a92f70aea39dc41690f3106a01f426c40ff80da00748a78ffd104e09f407f93f508b619548a58fda81ff01b400e946704fa453c3cc90f3053a0af40c88ffd104e015c23893f5090a060443d874b01fe1954809857b1fa9038e12b85d681bb0074006806d08f205240718e6b1eae009c8a782330f321e443ca90f3206a1e2496b83dd0226044406e810d1d89044e7de8655185e3f0a088d14f0f2a1e24a0b829d0466009c395939281c70074036814901c6044472389f91d550446015823323ba3cec712410d8056117401e915114d63242071c01d00da038c723914f1ffa209c8a586551ec5038e02b8471021a04f425f82ad2256519c05981791ce2195471a80e31ced043600e806d229e505c3cc829d21e6519c96b914f1ffa209c23f848508b621ec32a874b1fb5041e2ba8dfa81ff4d841e240fd80ae11c44e6841d0c16180488a40e5a2e651aa071c4f713fd037e516846f08a20a940ea8289224a0c8206ac58100f9031e81a945c81133ed47b2407d8dea0f9415e807d0ea100766f2801d018e00347c08081819644e200ec089018e02047c280bb0039031e72b80811f0a031c75a80d51e8636c489a8ffd104e452c97b8f8d27023e1a06ac47900063e2c72b9275201a3ff47c48827229619547c640c7912a395a00ecf87003a058205ec173263902ee23784b8816b00346fa40b18476019a047c4c309dd020e51b879480cf03840a782d700cd02066f2815502ae43b472b407d853a4d6203dc1511d3d01b623c806b800603da02ec8651d5501360a88a4280030a742e68000805f023c21c80fe803f038408840138df21e643cb8569209a4fdc6d0400b806a4ba40414005a3fa002c90f800502d5004637a86f71f35002e002800b1cae00cc06a8ebd000a002c72b80d50066470c0028f830016395c85c8f851d6a117406a831d1efa3e2c37c801f1e8606641c0862e8017001475a8011000600147c1845d016e3e2c0058f4d00ba3e12008c0051d6a000c0028f831f16013ca2c400b81623e22002d1fd001642e4008800d000a01341298035002639ac05e81430846048c0dd81ad00d617f488b937914e1004e008800d009a487c76286551f86001498881a301ed00466b58005009a094c01a809f002639fc18b911710ce0aa41e880108027002c85c8e6d1d8e013490f8fb9000603dc230827d0caa3f340028fa107ca4b2414e911d00263c4c7728145235a3f1c3c88587020d004e00590b91cda3b1c026921f1f72000c07b800504fa19547e68fa107ca4b2414e911d03aa00d40b3802f1f8e0d2437184c302b227a40098b62809b002c85c8081016a389400590b9001a39ac237845d00a233f405b8005006a027c44c806d009a11fc41388250f6240d403d8e7102be436c20e8641223a01f41c68e3480fb164c0b38ec30276443403e40b5801602dc040800301ee02d413e8a81014102d600180f704fa0204006819681030204763800b016e001402e8fa1000603dc23780511ad6002c85c8e6d016e164c0028035013e2264036804d01be02d478981671d8645bc0af90db221a107403e86410276447205ac14502a646b47e3879105fe202481a9031082605e4095800108664f3a040cec7001642e473680b71f72000c07b827d056602d47e3407d838a01f40e3407b85fe20242098179030e000202ec1d5006a027c73f8317050e191402e406b80a23dfc20d810d21fd017615482ab02e6164c38783f90eee0ec435a869d07ae01aa026c89900a2027c2ee8113009a48c486d404d80a211bc0ed803500f500463078010805f19540c14005a3fa002c85c8005001a00bc90f86551cd63b140408fc2805f002c85c8005001a000c27680f7016e1ce40178e471c4a397c739845d046a11fc413882d218e1f1c879877f204e04dc16082bb0bee08e409a402f8006001407b81a50006002c85c84ed10464eaa002c00b2172000c27680f70a1e3d646b28d691cda3b1c0178c170f321e442b490f30f9a) (q (ReplayFast.packedGroup 6 0x195c0768e6f024600a4031858b1cae39cc0708db7085a08f432c8e770afa1b045f38bf91945038673a8e731cde162c06d86591cee15f437986c1025603840868487194504ae7398e751c8e397c2e2823517fa2fe4664410d81c2332c20787190d4250f465f40ed824600a403880639cd639c482c881d1062018c32b8e711cd639cca1e84d10219018e7388657089616447358e73021a416440e88310aee134425490f106ba38d2014c123005204ac0318db7007a162c73780ed203e15f43c38e770f4e45bc2898e34825700a47378e75024639c42b780631b6e00f409580ec825b29ec86a8a7881db39bc25884b501da298a095cdb71ce2165473b81298962407c41e82a680c7036c21082ec8053048c234844b0966048c9908db71ce2118c090802900c605f407d8e34812f112c2348096803b112c00e4127946a328a00ec01d09f60e7a092c58b19aa0b72091c0eb007202341a58083804e020c60b411b82a6011a010c027229e08f4010411788d20a92089c2010549044621091a0821b196473b410784fa0422082c6591fb5040e22584b281ff11a425940fd94f2415c53a40fb88d2112c25d40f194223ffc50340ed8926124464940eb800a01f2073cf57285e3bc2072cde525ea3e02071c58b01b2062428381631d86509a05cc4670171038601a81b481bf194c00140dd87761c6206ac3ef024d031e7c280bda3aa379205dc15b2549023e90e84b1024215bc04740b98b06083c2028102816b3edc02040b19cd64bd47384001800204ca052c0010281028600086ce813700047d04093800238e2046c0011f0502260008e84810b0004802408180023a1a03ec0011bed01ce0008fb880df00047e2406d80023f1a034c0011f9901760008fc880b30004763404780023c4a022c0011cf101060008f5880730004736403180023a22017c0011dbd00ae090803d016100762c1844b08ce13ec9568561031a2a0c08280bd0cc648aa008cf7d00223e32006c15d1ebe3c6401882d709ea03840524001800211e4002400983aa0a240394007906a1d52000c009016a00240158107001201b400e80071b8611740068db7000200ac13e85811c0220240bc847f105e4eaa015c00900da00740038dc3001a36dc13e8124801b00240008451001a37ec015857901423802015c009001a37ec0008451000e370c22e846f08f2120441280a1054a40d48928e0109e2373c8e3817d007627fc25f813d016d003605d8000800f00245348dfb0aea00245348dfb08b60074040800d1b6d00060048df90af600246fc806d003a00ac6e1845d090220940008dfb000e36dc13e802f056e4f746f68dd91876373a003c0091bf601b400e845d0902209481a88270f62001c13d806d003a117424088270f62209481a8009105a43cc6fd800708de20d43e390c70072376409b8dfd0bbe195403e8e00800f13cc0048ded088e0a348e38ccf02fa001c14e8394800300246fc801d0056370c036845d0902209c7fe862508f200046db845504fa026c1d18a3880030024036801d08ba120441387b1000209dc13d8dd92086111a000c00908ba1204412882d21e640d441390c7007200046ec403f86a608d45fe403988ba002466f8ce300da007401b82891f6a075414e80b925f6391415d82bd008a011c11583b90fd6083440585a519a64e246554001801201b4240882d0efe43cc41380011bfa19541228e00805700246fc806d003a29a46fd845b010236dc13e802f185a37b494f8dd8801b046c03640018bd601b400e847904ee16ac11a85f700020aea004c06d003a00340048039005639ac7df827d047a4fd438a905323c2116c762829d00764e4c7de402b803a01b4015827d004e453c3ca8789007e010411e8d9d0e2a414c70380690636345468880ec80830074036802b007e0024766802728a100fe036801d0056453c3ca87890f2240c43cc8569004e09f42388059047a36749fa80e720a6381c034831b086610d422d912f053a0edc003803f008218ac3a5912b28ce02cc2d481791ae235d478b809302621fd495b8371112e4b0202cc06d003a00ac8a78ffd104e002453492f71fad00ae01c8009003a39cc015808d1c4900ae01c80091ce6007411e806d08e229a4738845b08fe209c01587b11c8e36c4898829d225602cc0bc8e3509ee4a7c88e833b048604b201cc01d001a00e4036800908f210ac7df823d00b201747b58ec480bb01b400e800d001200e423c842b1f7e08f407580599f7e18947ab825b09d500e601c845108de002423c8097016d00e602c80eb0071016601c801d011a00e400e800902723f4201cc0811d92002401c8ecc805720a43c488270f8e08f413b802b025d00e600e823d01c9002606a8059003a0034036805d00123ef47628039007a19547e18579090220b441290f3206a38241fa829d1e223ed40b48f571f3e01bc11982f08013017402c80090caa022406f803d00b20174042845b01fe120406388248113021403692f7104e20e406f8ed11d9212c4153408581d63b2a004c05d00b20024042808902520072044c01d046600ac79d8eca810b3d7475592f7104a40d489283f51de10026004805d80b2003423b805d1f7a116c2ba8f6b003a00340368f5704ee08cc21d91310076032c916405d80ae04f402e845101f6461202ec05900ba007423c806d0c4a) (ReplayFast.packedGroup 6 0x36dc3c68dce810f01f406f865700c24a7c005407b80fa018403cc46b25b101ce03e806101a64e0c030406b82e61b4c0e58bf7108a045202ec3d903c1011e87d816f010a096c2e28b228087133c26a866f05ee1b4201ac06502b6004a008c4b10099001601c800380060234002807d002201a4035827d0caa414c02e4011811a001403e806b229e1e64879827d000600f400882bb013608cc94f804080070234002807d00d6000c036803d053a519c0398fb100ba010c32a8069006a39fc8f18040806b02348a78799100a189404a809b0e160cec03c80350235000e002803d0006023403e834b229e1e4440b921d00e6015c238827d055a1ebc059817922b2011a01ac095007a06140ac809b1876021c020829d046600d2004c00900f50216004826481070024767407780123a7a03ac0091d55019e0048e2480cb002475f406380123b42030c0091b85016e0048eb480b30024765405180123b12027c0091d9901360048ec8805f002401740498662205201ec00900b100d682a8038805700648fa402782c64aac28b40218466019a00fc0df01ed006e13e8146802309ec06b400d82e251da005cde51bb237fc6fe801b0cb23802004c0df01ee002432b8011003e143c004800b0cb200d438f84b5004e00f400680e300a100360138011007a00d4004800b0cb2007c28784b50b8a1c7c015804900421be4006816300990126258850f096a1234027403d80220024005844d0cb2009c00f850f096a00d42e2871f242e012401e80518b16008437c8051001b1be4258800c80a3143c25a8cc11ec500f632c803d0a1e12d4258804f091a008437c800d81520032027cc97192a1be405640118012195c008404d89621782008c01f0a1e002432c8035004e171438f84b5288a00447a18f890b56330a01ec0e71eb900ae7b18dd9012e3d7200fc0270012002c32c802b006a00f432b871f0b8a007c12d8de918361374602401f889a2ec490b814b00923d6c7d18fd11f76007c78a404980662ec406c81110362119201ec0350056009c004800b089a036432c81712172164405c865701f6171412d8049007a0134a1d8a0d141e03a42d585771fbd013612d85c51bfa0d4c6e7823525b900f6056803c80933bc47a78dd902fe3d7201ec25b1f563e940a680378aee2ff201ac00b00520022015c0270012002c0148f7d1f0a113423490b90976195c7a18efd1bca00ac7c44029889a02ba013c009181a002a010cfab0de63302004c00901d600f4013800b0042026c0468041093e08cc09082d700de01840ae84b10929008600480eb007a009c005808d008208cc09080610f0e1e9c9d4849f008e144c0374009811a009c005849f00de12d4010809b04f612c40ae8289001228740518b308043002c01380eb011a127c037802102de28b425a806f052600dc02f93a903aa011c12880d5024212c40a88a9680434ea4023802100b9009e0758027005201b4023804d00dd00a6013800b01d600f40b8845100da023402383f50f421e248c580b4804f009c005865502c600a404d80350b2e43ac38f80491712057403740498dea1be40424035801603ac036912525ea01ca014c1690015009e075805f001610c4013806d08c600f47da829d2449009e2e2825b014a2fa402e85ab0081008611e80f8803b19bc9e0401b84ee06a2005c0290016006c6ff801d00c9006e014800b0036048c32b8021004e195c32c858b1bfa3804360857d0de604b424592970f2e413499a83a31b9d008601a804900e20082024c46902063e1201ac469020637e2013c083017900860108fd0803b006c0388122801703dc091801b0052027c0058271286e013c13e803503aa0c5c8388d43040a191415483d702322122005c0290036048c2c580db0cb2195c00e800b004e0144024846108d2016c8b684b50962056c0a38a6300263eac9d4923b1e39016e2c58f8d22da1e443cb8817209a179499a84bf25523bf2028cfbf1f8615f437986c10259009e2c5846901223e147dd827d080201248a1879118ae05b427885070c8a3c5401680748017027c06d858b08d2014421093091f2e076c02d8125099a1904819800b278e4dfa00ec12300361964990801c8037048c32b801b0052048c0138fd91f82088c78d80fb027d009e00d80290246018c01380ed018e3efc3c98fd0804f009c03b8dfb00423e1a03bc65901ca01dc0704063803600a409180f100c6413c7c3827d0962051c08240639f0a3eec0318fce81e3036c32c80f11f7e3f5c07d80f281e3112c2c88469012201dc7c38fbd1fb6100423080490d82450c3c880fb054a3c5c278923b0fde03f4313812c80ef112c2c880770d8203c482c881d106207bc25490f101e7416440c8ffd005a1ecc60e40f19f0209f488880fb1e2101de7c68fc300c703cc82c402781c23e2200dc0290246009c32b801b00c601dc03180c7818e03b66fd904f1bf1031e01080c6812f00f409440779bfe01968ea8fd280c7036c210801b0cb222ac360859e804f00a409193210cae018c6ff8fd91f163f7411e802708c601dc0be80fb1e35018e0918657264200a404b806300ca03866fe8fd7007a453c3c89035238e03ec78c406584fa00846fd80fb2222373a031d3210b2237947c38f891f1a03c403185770d823d0c1388065024d025e04b812280c703d46f240298246)))) (q (q (ReplayFast.packedGroup 6 0xcbc2f14039813e01fa013c0091aee35bc9f28cfc803b000401c8489003a004c39c8041004d00e600e8013000200d439c80290482007401c866b0cde1ce40098001006a00a40358a5d04421cfc523406b8012004c30b8083014a143408b40398e721b2c32b8000803b000400b8739003a002434b8035066a18e4882848901b900760048739002e0cd484a8391001a000431c801d006a004c01c811300021224085404380124252020c6e3005500e676980990099009e0138a4f149a1cf45244027804e2a243a58a7c804f1cfc3a28a7a8033067c02340178002005c00080350e72009c00c8028804f00042438a1a803300d41cf86450aba013200bc0170cae021200bc001091a286a000c001002b009c00c8090801b010c00b4001800e01bc0008289051a010404d8013019201b2000c27100d6000401c85a10f32201403780070e7202dc04880590056006419d837d0136004c1c18391001a1b8c3018240800300240508001002a010c1a38017802e01ea037c00900dd028600480a100b6029c0bb804300b20132053c38f005700ac04840a1814e0a34050407b80f6010c2228046810b287c51387410e8a1cf45118a1903ca2892004c009009e114400d40098012001201fc081021e0112011c075089a014401a804b00ae002c023808d007e09840118229022d017e05483fb010900b6016805e817700dc226859528c6197c1aa40b59de204047ad406180e60194320806080af00d4025805700b9017e02f825c8067017c12d400b8066002a02bc0570015014e029800a8097012c00540ad80b6115a04ec56f18b9023601b902a80f308f40034061805e00d404e841d090e077c95c4007811a01847c28657000e01e4056842c80f302d4057406180260182035c00b00960242030c0bd1cae3e1c27980792062023401a815b00d63bf48c3817900c203bc005406b9f0e01e440b808d00d60294005802f017502f67c380b500f2205c818808d006a01d477e919f02f20184032800b017748747c040b982f2019205ac051011901c620f807080f301e40098f8680f301e472b8837017501e641b80131f0e4a940a880751df9001e03c8006805700ac00340b3823e001a057d139000d01fe03f8006815b47f4003401b8036001a054c2d9000d029610d8006814707a400340a1a89a001a04ecd7d000d025e8ec8006812b48640034091a1f2001a043cf6b000d02168db800681074d3c003407da256001a03dd345000d01de8b3800680eb1e340034073a502001a038c8e5000d01ae950800680cf4a1c00340659142001a031c2af000d01868a3800680bb030c003405580aa001a02dc477000d0166156800680af0344003404b8096001a029c0cf000d01460698006809f032c003404d818a001a023c0c1000d010e0c28006807f062c003403d817e001a01bc0cd000d00d62358006805f015c003402d800e015410e90288053001c142805d0189009e1ef80068023001c02981950181002600380d3001243e2006c00708ee3d52004c00708ee034c2e98657269d001e003853f004d001e003804d00b200d4006806700220574004401180b200d40068067000e12d4008803d0c4a196403186f30052019438f869316ee058c0db819f19162ee41f28d04805300a401e400da7ca09f402d4009801205a40324007806a00bc02c800d00ce00f432b805b04fa00b401e859100b2112c02780372642196402880630aee1b04261803f029605cc04e80650f320f9437a8006807f00fc51c85011d8643c48da92ff198900fe5c3804316f100de02d804f0116002a006c03d0b22016c06f90b9001a002c03a82330cae196404285c504b600dc031403581be020a017c0710079009e009805880370ab487c82372499004e06f803f00b600bc01f8013004e019c023801b04fa066c031401b8026006c023803f004e019c017815b007e009c033827d00d6162c017804f021245b42588061006a036c1fc8164808f00fc041401b807e004c01380670036020a013c06b089a0364013401b805e00fc258801b008e018a009c03f002601da023c65f00d5004e01f80830026011c035803f0cae013a023c02f02a2017c035803f0bd608f40398067089a036402380650152458c03a4073805e05440834013805e01ac01f801309620184027865f084a018c0fd801b00cd004e01f802f00d6004c032815109ea12c4039851f10823664014806704fa45b2039c02f0de600fc035865900c5004e0a8827b0152018403a84b1289e004c8b6806680d700fc01e402f807e01ac01780ff009900be035803f076a00ba035c03f007a00fc225804c807f00fc0699382807f4e0c0658004802b28e4050400b80fa01840058491090e51340398dfb00fa1964700803f1bf215cc00a801f0de613cc030800b0922121c87d8db71b62396201fc06100fa002c248848d090e195c32c8e0100e611ac6728ce1250e01fc0f0803f07ee01ac085403f80c201f400584870922513200ac07d001612346f286571bfa037c6ec8609207a00fa005c07d00c201e403e86591c02379403d8ded07ca007c37a86571bfa037c0398dfb00c237e438f8573010e20fc2b488352712002c3aa85f3055a4474643801517dd021e0398dfb00fa19641c98e0080f701f432c8e01003e01cc6fd806100f637e4379808710d641345fd815b02a2) (ReplayFast.packedGroup 4 0x50ec5044011801239ba006cb9b007a2832005c0090002004c005800d0b3d003e003827d1fae456478c400d8cb2000a005c00300a200d41ee800b00ea00340088023002a07240e3804d008e04740b7800f007602341318ce7017600040038f1d1f5600847b1401582f200240008075004602ec7ea81011e390046000800900a200d400985951fb63f5478e8fc3016612d40a8808f098612c4025801916e10036001805100c1002e0018051015e000400480031cd639dc2ca80131ce239bc0288035016612d4a1e92ae8007000c0058013001a00c4008805300f2016401f80090112016c017807d012e05e408080928023016400480130112020402d8073009a01740228179013a012a006c04f00ea018c0158015015e019c02c824d051a02b41f1400b80021954034400180020016028804f000900060008271002900060048017000200d439c8013003a02a425a800b073606740d781b707fa028c024400b803a005c0068009000200d4054800700261ce4146844d00ea3edc03b80ab07fa21b401481790356002c1988043016a08cc1488025181100360048001096a00740098027001a50f44f380091cde027c01a81d302ba02940088e6300aa063a006c0090026009c25a801d002e00e461582270706003201cc739000200d40548cdd0072)) (q (ReplayFast.packedGroup 3 0xd540038087287600cc00b4003800e00c404a801b002a001405c8003005e007c009802b001e39ca001c01b012a002400f8079011600940098005003239c403980650ade05e4006800b065a000a012c01b002b013c0438063005a005200dc01f004a022c008c01b0039002600880090042009a008c007003e022c008801b809e00a400d402d80b6027c02f4003805a000a01ac057000500c60388002805702940014029889a000a005c00b149100060008fc2801300247e84027801200047ea402580023f7a011c0011ec5008632f8002803b000473b40198b2a000a00bc0030016113401b94630eea2f6a00ac00b0066) (q (ReplayFast.packedGroup 1 0x1400840098006002c002800923960002005c005010e0072002c0130042000c003801f000a022c8a78fbf233a3f5a002c005000602c2002c0030042) (ReplayFast.packedGroup 0 0x2c8035003e000c00380050012002c8a787950f1200048dd80228017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32591 : (runProg 6 (evenMask 217) (s32591,get4 s32591 0) p32591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h74 h80 h85 h88 h98 h108 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s32591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3599,Z7804,(R u1 Z3 1)⟩,⟨Z926,(R Z4783 u8 8),Z926,Z926⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5400,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2676,(R (R Z6847 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨Z187,Z3859,Z187,Z187⟩,⟨Z1113,(R Z4892 u8 8),Z1113,Z1113⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5710 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),Z7006,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z512,Z4204,Z512,Z512⟩,⟨(R u91 Z1387 91),Z5040,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),Z6070,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3188,(R Z7335 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R Z749 u16 16),Z4544,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1527,Z5171,Z1527,Z1527⟩,⟨(R u44 Z2452 44),(R (R Z6566 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3339,(R (R (R Z7643 u34 34) u88 88) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),(R Z4807 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1851,(R Z5465 u36 36),Z1851,Z1851⟩,⟨(R u37 Z2706 37),Z6885,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z287,Z3890,Z287,Z287⟩,⟨Z1156,Z4919,Z1156,Z1156⟩,⟨(R u121 Z2102 121),(R Z5767 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2978 121),Z7059,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4292,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1403 27),Z5081,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2355 u38 38),(R (R Z6254 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3209,Z7365,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z808 80),Z4616,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1544,Z5239,Z1544,Z1544⟩,⟨(R u121 Z2529 121),Z6619,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3385,(R (R Z7689 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3749,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1010,(R Z4843 u8 8),Z1010,Z1010⟩,⟨(R u101 Z1891 101),(R Z5550 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 (R u119 Z2839 119) 120),Z6931,(R u120 (R u119 Z2839 119) 120),(R u120 (R u119 Z2839 119) 120)⟩⟩,⟨⟨(R Z348 u69 69),(R Z4032 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4967,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2172 44),Z5800,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u44 Z3069 44),Z7119,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4384 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1475 85),Z5115,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2388,(R (R (R Z6454 u34 34) u88 88) u98 98),Z2388,Z2388⟩,⟨Z3270,(R Z7501 u88 88),Z3270,Z3270⟩⟩,⟨⟨(R u80 Z824 80),Z4700,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u27 Z1566 27),Z5305,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2588 u98 98),Z6737,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3465,(R (R Z7738 u34 34) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3799,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1069 85),(R Z4868 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1971 37),Z5618,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 (R Z2911 u88 88) 120),(R Z6978 u88 88),(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4116,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1354 u74 74),Z5000,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2230 44),(R (R Z5990 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3143 121),Z7147,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z695 u16 16),Z4468,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1508,Z5139,Z1508,Z1508⟩,⟨Z2429,(R (R Z6534 u34 34) u98 98),Z2429,Z2429⟩,⟨(R u120 Z3298 120),(R (R Z7528 u34 34) u98 98),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z896,(R Z4756 u8 8),Z896,Z896⟩,⟨Z1615,Z5372,Z1615,Z1615⟩,⟨(R u119 Z2627 119),Z6801,(R u119 Z2627 119),(R u119 Z2627 119)⟩,⟨Z3551,(R (R Z7767 u34 34) u98 98),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,Z7809,(R u1 Z10 1)⟩,⟨Z930,(R Z4788 u8 8),Z930,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5415,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2681,Z6852,Z2681,Z2681⟩⟩,⟨⟨Z191,Z3864,Z191,Z191⟩,⟨(R u85 Z1127 85),(R Z4903 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u120 Z2051 120),(R Z5716 u36 36),(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R u57 Z2948 57),Z7012,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4244,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),Z5060,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2320 101),Z6086,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3196,(R (R Z7343 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z754 80),(R Z4560 u36 36),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1531,Z5176,Z1531,Z1531⟩,⟨Z2469,Z6578,Z2469,Z2469⟩,⟨Z3353,(R (R (R Z7648 u34 34) u88 88) u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3691,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z985,(R (R Z4816 u8 8) u36 36),Z985,Z985⟩,⟨(R (R Z1866 u98 98) u108 108),Z5492,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2771,Z6893,Z2771,Z2771⟩⟩,⟨⟨(R Z294 u69 69),(R Z3980 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4925,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2117,(R Z5774 u36 36),Z2117,Z2117⟩,⟨(R u121 Z2982 121),Z7084,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z621,Z4312,Z621,Z621⟩,⟨(R u91 Z1423 91),Z5086,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2366,Z6274,Z2366,Z2366⟩,⟨Z3234,Z7371,Z3234,Z3234⟩⟩,⟨⟨(R u80 Z812 80),Z4632,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1548,Z5245,Z1548,Z1548⟩,⟨Z2552,Z6674,Z2552,Z2552⟩,⟨Z3415,(R (R Z7694 u34 34) u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,(R Z4852 u8 8),Z1018,Z1018⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z5587,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u119 Z2850 119),Z6950,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z380,Z4052,Z380,Z380⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4983,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2207,Z5840,Z2207,Z2207⟩,⟨Z3091,(R (R Z7131 u34 34) u98 98),Z3091,Z3091⟩⟩,⟨⟨(R Z670 u69 69),Z4412,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1482 85),Z5120,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2404,(R Z6469 u88 88),Z2404,Z2404⟩,⟨Z3277,(R Z7506 u88 88),Z3277,Z3277⟩⟩,⟨⟨(R u80 Z828 80),Z4728,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u91 Z1580 91),Z5327,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2592 u98 98),Z6743,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3491,(R (R Z7744 u34 34) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3813,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z4874 u8 8),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z5661,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u121 Z2930 121),Z6989,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1358 u74 74),(R Z5018 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2239 44),Z5998,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3158,Z7162,Z3158,Z3158⟩⟩,⟨⟨Z705,Z4488,Z705,Z705⟩,⟨Z1512,(R Z5152 u36 36),Z1512,Z1512⟩,⟨Z2433,(R (R Z6539 u34 34) u98 98),Z2433,Z2433⟩,⟨Z3303,Z7535,Z3303,Z3303⟩⟩,⟨⟨Z905,(R Z4760 u8 8),Z905,Z905⟩,⟨Z1628,(R Z5376 u36 36),Z1628,Z1628⟩,⟨Z2644,(R Z6823 u88 88),Z2644,Z2644⟩,⟨Z3570,Z7775,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z7836,(R u65 Z21 65)⟩,⟨Z934,(R Z4794 u8 8),Z934,Z934⟩,⟨Z1791,Z5436,Z1791,Z1791⟩,⟨(R u120 Z2686 120),Z6858,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3874,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1131 85),Z4908,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u120 Z2056 120),Z5737,(R u120 Z2056 120),(R u120 Z2056 120)⟩,⟨(R u57 Z2953 57),Z7024,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4260,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),Z5067,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2341,(R (R Z6129 u34 34) u98 98),Z2341,Z2341⟩,⟨Z3201,(R (R Z7353 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z759 80),(R Z4580 u36 36),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1535,Z5184,Z1535,Z1535⟩,⟨(R u80 Z2476 80),Z6588,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3372,(R Z7656 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3697,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1000,(R Z4827 u8 8),Z1000,Z1000⟩,⟨(R (R Z1870 u98 98) u108 108),Z5509,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u120 Z2790 120),(R Z6920 u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z298 u69 69),(R Z3996 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u119 Z1194 119),Z4932,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z5780 u36 36),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7090,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z644,Z4344,Z644,Z644⟩,⟨(R u91 Z1427 91),Z5093,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,Z6358,Z2374,Z2374⟩,⟨(R u119 Z3246 119),Z7376,(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨(R u80 Z816 80),Z4656,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1552,(R Z5274 u36 36),Z1552,Z1552⟩,⟨(R Z2565 u34 34),Z6715,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3443,Z7700,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3783,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1030,(R (R Z4859 u8 8) u36 36),Z1030,Z1030⟩,⟨(R u101 Z1940 101),Z5593,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 (R u119 Z2887 119) 120),Z6956,(R u120 (R u119 Z2887 119) 120),(R u120 (R u119 Z2887 119) 120)⟩⟩,⟨⟨Z386,Z4080,Z386,Z386⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4988,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2219 u108 108),Z5854,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3102 u108 108),(R (R Z7136 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4432 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1500,Z5125,Z1500,Z1500⟩,⟨Z2414,(R (R Z6493 u34 34) u98 98),Z2414,Z2414⟩,⟨(R Z3288 u56 56),Z7513,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z852 u21 21),(R (R Z4741 u8 8) u36 36),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1590 91),Z5347,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2604,Z6774,Z2604,Z2604⟩,⟨Z3512,(R (R Z7755 u34 34) u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z176,Z3823,Z176,Z176⟩,⟨Z1095,(R Z4881 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1997 101),(R Z5671 u36 36),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2934 121),(R (R Z6996 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4156,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1378 91),Z5023,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,Z6026,Z2276,Z2276⟩,⟨Z3169,(R (R Z7310 u34 34) u98 98),Z3169,Z3169⟩⟩,⟨⟨(R u80 Z712 80),Z4508,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1516,Z5157,Z1516,Z1516⟩,⟨Z2437,(R (R Z6549 u34 34) u98 98),Z2437,Z2437⟩,⟨(R u120 Z3307 120),Z7543,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z911,(R Z4766 u8 8),Z911,Z911⟩,⟨(R Z1632 u16 16),(R Z5381 u36 36),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2656,Z6833,Z2656,Z2656⟩,⟨Z3577,Z7786,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),(R Z4802 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1814,Z5457,Z1814,Z1814⟩,⟨(R u120 Z2691 120),Z6870,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3881,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1141,Z4913,Z1141,Z1141⟩,⟨(R u57 Z2070 57),(R Z5760 u36 36),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2974 121),Z7030,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4276 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1399 27),Z5074,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2350 u38 38),Z6138,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3205,(R (R Z7358 u34 34) u98 98),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z804 80),Z4596,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1539,Z5199,Z1539,Z1539⟩,⟨(R u57 Z2490 57),Z6599,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3378,(R Z7674 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3743,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1004,(R Z4838 u8 8),Z1004,Z1004⟩,⟨(R u37 Z1885 37),(R Z5542 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2794 120),Z6924,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4016 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1212,Z4940,Z1212,Z1212⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5789,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7113 u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z654,Z4364,Z654,Z654⟩,⟨Z1446,(R Z5105 u36 36),Z1446,Z1446⟩,⟨Z2379,Z6370,Z2379,Z2379⟩,⟨Z3264,Z7387,Z3264,Z3264⟩⟩,⟨⟨(R u80 Z820 80),Z4676,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u27 Z1559 27),Z5283,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2578,Z6722,Z2578,Z2578⟩,⟨Z3451,(R (R Z7733 u34 34) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3789,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1037 u88 88),(R (R Z4863 u8 8) u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1959 37),Z5601,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 (R u119 Z2893 119) 120),(R Z6973 u88 88),(R u120 (R u119 Z2893 119) 120),(R u120 (R u119 Z2893 119) 120)⟩⟩,⟨⟨(R u80 Z394 80),Z4096,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1329,Z4995,Z1329,Z1329⟩,⟨(R u44 Z2224 44),(R Z5981 u88 88),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z3118 57),Z7141,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u10 Z688 10),Z4448,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1504,Z5133,Z1504,Z1504⟩,⟨Z2420,Z6498,Z2420,Z2420⟩,⟨(R u120 Z3292 120),(R (R Z7523 u34 34) u98 98),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4752 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1597 91),Z5360,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2619 u55 55),(R (R Z6796 u34 34) u98 98),(R Z2619 u55 55),(R Z2619 u55 55)⟩,⟨Z3545,(R (R Z7760 u34 34) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z182,Z3837,Z182,Z182⟩,⟨Z1109,(R Z4886 u8 8),Z1109,Z1109⟩,⟨Z2011,Z5688,Z2011,Z2011⟩,⟨(R u121 Z2939 121),Z7001,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z481 10),Z4172,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1382 91),Z5033,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2294 37),(R Z6053 u88 88),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3178,Z7317,Z3178,Z3178⟩⟩,⟨⟨Z724,Z4524,Z724,Z724⟩,⟨Z1520,Z5165,Z1520,Z1520⟩,⟨Z2443,(R (R Z6554 u34 34) u98 98),Z2443,Z2443⟩,⟨Z3317,Z7558,Z3317,Z3317⟩⟩,⟨⟨Z920,(R Z4777 u8 8),Z920,Z920⟩,⟨(R u80 Z1648 80),Z5390,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z6842 u34 34) u98 98),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3591,Z7791,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,Z7805,(R u1 Z5 1)⟩,⟨Z927,(R Z4784 u8 8),Z927,Z927⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5401,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u120 Z2678 120),Z6848,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z188,Z3860,Z188,Z188⟩,⟨Z1114,(R Z4896 u8 8),Z1114,Z1114⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5711 u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2945 121),Z7008,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4212,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),Z5042,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),Z6072,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3192,(R Z7338 u88 88),Z3192,Z3192⟩⟩,⟨⟨(R u80 Z751 80),Z4548,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1528,Z5172,Z1528,Z1528⟩,⟨Z2463,(R (R Z6568 u34 34) u98 98),Z2463,Z2463⟩,⟨Z3341,(R (R (R Z7644 u34 34) u88 88) u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z977 91),(R Z4810 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1854,(R Z5466 u36 36),Z1854,Z1854⟩,⟨(R u37 Z2708 37),(R Z6889 u88 88),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z288,Z3891,Z288,Z288⟩,⟨(R (R Z1170 u21 21) u55 55),Z4921,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u121 Z2106 121),(R Z5771 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2979 121),Z7060,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4296,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1404 27),Z5082,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2361,(R (R Z6256 u34 34) u98 98),Z2361,Z2361⟩,⟨Z3210,Z7366,Z3210,Z3210⟩⟩,⟨⟨(R u80 Z809 80),Z4620,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1545,Z5240,Z1545,Z1545⟩,⟨(R Z2537 u117 117),Z6626,(R Z2537 u117 117),(R Z2537 u117 117)⟩,⟨Z3388,(R (R Z7691 u34 34) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3750,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1011,(R Z4846 u8 8),Z1011,Z1011⟩,⟨(R u101 Z1894 101),Z5567,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 (R u119 Z2840 119) 120),(R Z6947 u88 88),(R u120 (R u119 Z2840 119) 120),(R u120 (R u119 Z2840 119) 120)⟩⟩,⟨⟨(R Z349 u69 69),(R Z4040 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4977,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2175 44),Z5805,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u44 Z3072 44),Z7124,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z666 u69 69),Z4388,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1476,Z5116,Z1476,Z1476⟩,⟨Z2389,(R (R (R Z6456 u34 34) u88 88) u98 98),Z2389,Z2389⟩,⟨Z3271,(R (R (R Z7502 u34 34) u88 88) u98 98),Z3271,Z3271⟩⟩,⟨⟨(R u80 Z825 80),Z4704,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u27 Z1570 27),(R Z5317 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2589,(R (R Z6738 u34 34) u98 98),Z2589,Z2589⟩,⟨Z3483,(R (R Z7740 u34 34) u98 98),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3800,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1070 85),(R Z4869 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1973 37),Z5636,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2923 57),(R (R Z6982 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4120,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1355,Z5003,Z1355,Z1355⟩,⟨(R u44 Z2233 44),(R (R Z5991 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3144 121),Z7148,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4472,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1509,Z5140,Z1509,Z1509⟩,⟨Z2430,(R (R Z6536 u34 34) u98 98),Z2430,Z2430⟩,⟨(R u120 Z3299 120),(R (R Z7530 u34 34) u98 98),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z898,(R Z4757 u8 8),Z898,Z898⟩,⟨Z1617,(R Z5373 u36 36),Z1617,Z1617⟩,⟨(R u119 Z2632 119),Z6803,(R u119 Z2632 119),(R u119 Z2632 119)⟩,⟨Z3564,Z7770,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,Z7811,(R u1 Z15 1)⟩,⟨Z931,(R (R Z4789 u8 8) u36 36),Z931,Z931⟩,⟨Z1765,Z5417,Z1765,Z1765⟩,⟨Z2683,Z6853,Z2683,Z2683⟩⟩,⟨⟨Z192,Z3866,Z192,Z192⟩,⟨(R u85 Z1128 85),Z4904,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u120 Z2053 120),Z5723,(R u120 Z2053 120),(R u120 Z2053 120)⟩,⟨(R u57 Z2950 57),Z7013,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4248,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),Z5061,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),Z6090,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3197,Z7344,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z755 80),(R Z4564 u36 36),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1532,Z5177,Z1532,Z1532⟩,⟨(R u80 Z2470 80),Z6580,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3355,(R (R (R Z7649 u34 34) u88 88) u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3692,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R Z4819 u8 8),Z989,Z989⟩,⟨(R Z1867 u98 98),Z5506,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6897,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z295 u69 69),(R Z3984 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4928,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u44 Z2118 44),(R Z5776 u36 36),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2998,(R (R Z7085 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z640,Z4320,Z640,Z640⟩,⟨(R u91 Z1424 91),Z5089,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,Z6276,Z2367,Z2367⟩,⟨(R Z3236 u55 55),Z7372,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u80 Z813 80),Z4640,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1549,Z5266,Z1549,Z1549⟩,⟨Z2554,Z6688,Z2554,Z2554⟩,⟨Z3417,(R (R Z7696 u34 34) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3775,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,(R Z4856 u8 8),Z1019,Z1019⟩,⟨(R u101 Z1933 101),(R Z5588 u36 36),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u119 Z2852 119),Z6951,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u80 Z381 80),Z4060,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4984,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2209,Z5850,Z2209,Z2209⟩,⟨(R Z3099 u108 108),(R (R Z7132 u34 34) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z671,Z4416,Z671,Z671⟩,⟨(R u85 Z1487 85),Z5121,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2406,(R Z6470 u88 88),Z2406,Z2406⟩,⟨Z3280,(R Z7507 u88 88),Z3280,Z3280⟩⟩,⟨⟨(R u80 Z829 80),Z4732,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R u91 Z1584 91),Z5333,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2593 u98 98),Z6765,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3493,(R (R Z7745 u34 34) u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z172,Z3814,Z172,Z172⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z4875 u8 8),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u101 Z1988 101),(R Z5664 u36 36),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2931 121),(R (R Z6992 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1363 27),(R Z5020 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2242 44),Z6014,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3160,Z7166,Z3160,Z3160⟩⟩,⟨⟨Z706,Z4492,Z706,Z706⟩,⟨Z1513,(R Z5154 u36 36),Z1513,Z1513⟩,⟨Z2434,(R (R Z6540 u34 34) u98 98),Z2434,Z2434⟩,⟨(R u120 Z3304 120),Z7536,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z906,(R Z4761 u8 8),Z906,Z906⟩,⟨(R Z1629 u16 16),(R Z5377 u36 36),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2647,(R Z6824 u88 88),Z2647,Z2647⟩,⟨Z3572,Z7782,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z4796 u8 8),Z935,Z935⟩,⟨Z1799,Z5441,Z1799,Z1799⟩,⟨Z2687,Z6859,Z2687,Z2687⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3875,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1138,Z4909,Z1138,Z1138⟩,⟨(R u120 Z2057 120),(R Z5754 u36 36),(R u120 Z2057 120),(R u120 Z2057 120)⟩,⟨(R u57 Z2954 57),Z7026,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4264,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1396 27),Z5070,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2342,(R (R Z6130 u34 34) u98 98),Z2342,Z2342⟩,⟨Z3202,(R (R Z7354 u34 34) u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z760 80),(R Z4584 u36 36),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1536,Z5185,Z1536,Z1536⟩,⟨(R u80 Z2477 80),Z6590,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3373,(R Z7662 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3699,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,(R (R Z4828 u8 8) u36 36),Z1001,Z1001⟩,⟨(R u37 Z1879 37),Z5516,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2791 120),Z6921,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z300,(R Z4000 u8 8),Z300,Z300⟩,⟨Z1202,Z4934,Z1202,Z1202⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5782 u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7107 u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z647,Z4348,Z647,Z647⟩,⟨(R u91 Z1428 91),Z5100,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,(R (R Z6362 u34 34) u98 98),Z2376,Z2376⟩,⟨(R u119 Z3251 119),Z7383,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u80 Z817 80),Z4664,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1553,(R Z5275 u36 36),Z1553,Z1553⟩,⟨(R Z2566 u34 34),Z6717,(R Z2566 u34 34),(R Z2566 u34 34)⟩,⟨Z3445,Z7701,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3784,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,(R (R Z4860 u8 8) u36 36),Z1031,Z1031⟩,⟨(R u101 Z1941 101),Z5595,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 (R u119 Z2888 119) 120),Z6958,(R u120 (R u119 Z2888 119) 120),(R u120 (R u119 Z2888 119) 120)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4084 u36 36),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1307,Z4989,Z1307,Z1307⟩,⟨(R Z2220 u108 108),Z5954,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3103 u108 108),Z7137,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z679,Z4436,Z679,Z679⟩,⟨Z1501,(R Z5128 u36 36),Z1501,Z1501⟩,⟨Z2415,(R (R Z6494 u34 34) u98 98),Z2415,Z2415⟩,⟨(R Z3289 u56 56),Z7516,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4748 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),Z5349,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2615 u55 55),Z6776,(R Z2615 u55 55),(R Z2615 u55 55)⟩,⟨Z3515,(R (R Z7756 u34 34) u98 98),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z179,Z3830,Z179,Z179⟩,⟨Z1106,(R Z4882 u8 8),Z1106,Z1106⟩,⟨(R u119 (R u101 Z1998 101) 119),Z5674,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u121 Z2935 121),(R (R Z6997 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4160,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1379 91),Z5026,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),Z6030,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3172,Z7311,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z713 80),Z4512,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1517,Z5158,Z1517,Z1517⟩,⟨Z2438,(R (R Z6550 u34 34) u98 98),Z2438,Z2438⟩,⟨(R u120 Z3308 120),Z7552,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z913,(R Z4767 u8 8),Z913,Z913⟩,⟨(R u80 Z1635 80),Z5382,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2662,Z6835,Z2662,Z2662⟩,⟨Z3578,Z7787,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z964 91),(R (R Z4803 u8 8) u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1815,Z5461,Z1815,Z1815⟩,⟨(R u120 Z2692 120),Z6873,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3882,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1147 u88 88),Z4914,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2086,(R Z5761 u36 36),Z2086,Z2086⟩,⟨(R u121 Z2975 121),Z7033,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z560,Z4280,Z560,Z560⟩,⟨(R u27 Z1400 27),Z5075,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2351 u38 38),Z6140,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3206,(R (R Z7359 u34 34) u98 98),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z805 80),Z4600,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1540,Z5201,Z1540,Z1540⟩,⟨(R u57 Z2499 57),Z6614,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3380,(R Z7675 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3745,Z88,Z88⟩,⟨Z1005,(R (R Z4839 u8 8) u36 36),Z1005,Z1005⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5543 u36 36),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u120 Z2795 120),Z6926,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4020 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4945,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2168 u74 74) u98 98),Z5790,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7114 u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z656,Z4368,Z656,Z656⟩,⟨Z1447,Z5107,Z1447,Z1447⟩,⟨Z2380,Z6377,Z2380,Z2380⟩,⟨Z3265,Z7388,Z3265,Z3265⟩⟩,⟨⟨(R u80 Z821 80),Z4684,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u27 Z1560 27),Z5292,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2580,Z6723,Z2580,Z2580⟩,⟨Z3456,(R (R Z7735 u34 34) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),(R (R Z4865 u8 8) u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1960 37),Z5606,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2896 120),(R Z6974 u88 88),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u80 Z397 80),Z4100,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1344,Z4996,Z1344,Z1344⟩,⟨(R u44 Z2226 44),(R Z5982 u88 88),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z3132 121),Z7142,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4452,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1505,Z5135,Z1505,Z1505⟩,⟨Z2421,Z6500,Z2421,Z2421⟩,⟨Z3293,(R (R Z7525 u34 34) u98 98),Z3293,Z3293⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4753 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1598 91),(R Z5363 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2620 u55 55),Z6797,(R Z2620 u55 55),(R Z2620 u55 55)⟩,⟨Z3546,(R (R Z7762 u34 34) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z184,Z3841,Z184,Z184⟩,⟨Z1110,(R Z4887 u8 8),Z1110,Z1110⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5695,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2940 121),Z7003,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z482 10),Z4180,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1383 91),Z5034,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2304 101),(R (R Z6062 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3179,Z7319,Z3179,Z3179⟩⟩,⟨⟨Z735,Z4528,Z735,Z735⟩,⟨Z1522,Z5167,Z1522,Z1522⟩,⟨(R u44 Z2446 44),(R (R Z6556 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3319,Z7560,Z3319,Z3319⟩⟩,⟨⟨Z922,(R Z4778 u8 8),Z922,Z922⟩,⟨(R u80 Z1651 80),Z5394,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z6843 u34 34) u98 98),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3593,Z7793,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3603,Z7807,(R u1 Z6 1)⟩,⟨Z928,(R Z4786 u8 8),Z928,Z928⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5406,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2679 120),Z6850,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z189,Z3861,Z189,Z189⟩,⟨Z1115,(R Z4901 u8 8),Z1115,Z1115⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5714 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2946,Z7010,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z524 27),(R Z4216 u36 36),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1389 91),Z5048,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),Z6082,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3193,(R Z7339 u88 88),Z3193,Z3193⟩⟩,⟨⟨(R u80 Z752 80),Z4552,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1529,Z5173,Z1529,Z1529⟩,⟨Z2464,Z6570,Z2464,Z2464⟩,⟨Z3351,(R (R (R Z7646 u34 34) u88 88) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨(R u91 Z979 91),(R Z4811 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1863,(R Z5472 u36 36),Z1863,Z1863⟩,⟨Z2753,(R (R Z6891 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨Z289,Z3930,Z289,Z289⟩,⟨(R (R Z1174 u21 21) u55 55),Z4923,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u121 Z2109 121),(R Z5772 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2980 121),Z7064,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4304,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1421 91),Z5083,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2362,Z6258,Z2362,Z2362⟩,⟨Z3211,Z7367,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z810 80),Z4624,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1546,Z5241,Z1546,Z1546⟩,⟨Z2541,Z6658,Z2541,Z2541⟩,⟨Z3390,(R (R Z7692 u34 34) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3754,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1013,(R Z4847 u8 8),Z1013,Z1013⟩,⟨(R u101 Z1895 101),Z5572,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 (R u119 Z2841 119) 120),Z6948,(R u120 (R u119 Z2841 119) 120),(R u120 (R u119 Z2841 119) 120)⟩⟩,⟨⟨(R Z350 u69 69),(R Z4044 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4979,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2179 44),Z5820,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z3074,(R (R Z7128 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R Z668 u69 69),Z4400,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1477,(R Z5117 u36 36),Z1477,Z1477⟩,⟨Z2392,(R Z6458 u88 88),Z2392,Z2392⟩,⟨Z3274,(R Z7503 u88 88),Z3274,Z3274⟩⟩,⟨⟨(R u80 Z826 80),Z4708,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u27 Z1571 27),Z5318,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2590 u98 98),Z6739,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3488,(R (R Z7742 u34 34) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3810,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1073 85),(R Z4870 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1985 101),Z5644,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2925 57),Z6983,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4124,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1356 u74 74),(R Z5013 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2235 44),(R (R Z5992 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3150 121),Z7149,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4476 u36 36),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1510,Z5146,Z1510,Z1510⟩,⟨Z2431,(R (R Z6537 u34 34) u98 98),Z2431,Z2431⟩,⟨(R u120 Z3301 120),Z7533,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z901,(R (R Z4758 u8 8) u36 36),Z901,Z901⟩,⟨Z1621,(R Z5374 u36 36),Z1621,Z1621⟩,⟨(R u119 Z2633 119),(R (R (R Z6819 u34 34) u88 88) u98 98),(R u119 Z2633 119),(R u119 Z2633 119)⟩,⟨Z3566,Z7771,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7812,(R u1 Z18 1)⟩,⟨Z932,(R Z4792 u8 8),Z932,Z932⟩,⟨(R Z1787 u36 36),Z5431,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 Z2684 120),Z6855,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z193,Z3868,Z193,Z193⟩,⟨(R u85 Z1129 85),Z4905,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u120 Z2054 120),Z5735,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u57 Z2951 57),Z7015,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4252,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),Z5065,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2325,(R Z6122 u88 88),Z2325,Z2325⟩,⟨Z3198,Z7347,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z757 80),(R Z4568 u36 36),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1533,Z5178,Z1533,Z1533⟩,⟨(R u80 Z2471 80),Z6582,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3357,(R (R (R Z7651 u34 34) u88 88) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3694,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z992,(R Z4824 u8 8),Z992,Z992⟩,⟨(R (R Z1868 u98 98) u108 108),Z5507,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6898,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z296 u69 69),(R Z3988 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4930,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u44 (R u10 Z2121 10) 44),(R Z5777 u36 36),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7086,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z642,Z4328,Z642,Z642⟩,⟨(R u91 Z1425 91),Z5090,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,Z6278,Z2368,Z2368⟩,⟨(R Z3237 u55 55),Z7373,(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩,⟨⟨(R u80 Z814 80),Z4644,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1550,(R Z5269 u36 36),Z1550,Z1550⟩,⟨Z2559,Z6690,Z2559,Z2559⟩,⟨Z3420,Z7697,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3776,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,(R Z4857 u8 8),Z1025,Z1025⟩,⟨(R u101 Z1935 101),Z5589,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u119 (R Z2858 u117 117) 119),Z6953,(R u119 (R Z2858 u117 117) 119),(R u119 (R Z2858 u117 117) 119)⟩⟩,⟨⟨Z383,Z4072,Z383,Z383⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4985,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2214,Z5851,Z2214,Z2214⟩,⟨Z3100,(R (R Z7133 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u10 Z676 10),Z4424,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1493 85),Z5122,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2411,(R Z6471 u88 88),Z2411,Z2411⟩,⟨Z3283,(R Z7509 u88 88),Z3283,Z3283⟩⟩,⟨⟨Z830,(R Z4733 u8 8),Z830,Z830⟩,⟨(R u91 Z1585 91),Z5340,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2594,(R Z6767 u88 88),Z2594,Z2594⟩,⟨Z3495,(R (R Z7747 u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z173,Z3816,Z173,Z173⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z4876 u8 8),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u101 Z1995 101),(R Z5665 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2932 121),(R (R Z6993 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4148,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1368 27),Z5021,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6016,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3161,Z7169,Z3161,Z3161⟩⟩,⟨⟨Z707,Z4496,Z707,Z707⟩,⟨Z1514,(R Z5155 u36 36),Z1514,Z1514⟩,⟨Z2435,(R (R Z6546 u34 34) u98 98),Z2435,Z2435⟩,⟨(R u120 Z3305 120),Z7538,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z907,(R Z4762 u8 8),Z907,Z907⟩,⟨(R Z1630 u16 16),(R Z5379 u36 36),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2649,(R (R Z6829 u34 34) u98 98),Z2649,Z2649⟩,⟨Z3574,Z7783,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z941 27),(R Z4797 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1812,Z5443,Z1812,Z1812⟩,⟨Z2688,Z6860,Z2688,Z2688⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z1139,Z4910,Z1139,Z1139⟩,⟨Z2059,(R Z5755 u36 36),Z2059,Z2059⟩,⟨(R u57 Z2955 57),Z7027,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4268,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1397 27),Z5071,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2345,(R (R Z6131 u34 34) u98 98),Z2345,Z2345⟩,⟨Z3203,(R (R Z7356 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z761,(R Z4588 u36 36),Z761,Z761⟩,⟨Z1537,Z5190,Z1537,Z1537⟩,⟨(R u80 Z2481 80),Z6592,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3375,(R Z7663 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3729,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,(R Z4836 u8 8),Z1002,Z1002⟩,⟨(R u37 Z1880 37),Z5525,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2792 120),(R (R Z6922 u34 34) u98 98),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z320,(R Z4008 u8 8),Z320,Z320⟩,⟨Z1203,Z4935,Z1203,Z1203⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5787 u36 36),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7108 u34 34) u88 88) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z650,Z4352,Z650,Z650⟩,⟨(R u91 Z1429 91),Z5102,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,(R (R Z6364 u34 34) u98 98),Z2377,Z2377⟩,⟨(R u119 Z3257 119),Z7384,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u80 Z818 80),Z4668,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u27 Z1554 27),(R Z5276 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2571,(R Z6719 u88 88),Z2571,Z2571⟩,⟨Z3446,Z7702,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3786,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,(R (R Z4861 u8 8) u36 36),Z1035,Z1035⟩,⟨(R Z1957 u98 98),Z5596,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u120 (R u119 Z2890 119) 120),(R Z6971 u88 88),(R u120 (R u119 Z2890 119) 120),(R u120 (R u119 Z2890 119) 120)⟩⟩,⟨⟨(R u80 Z390 80),Z4088,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1322,(R Z4992 u36 36),Z1322,Z1322⟩,⟨(R Z2221 u108 108),Z5958,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z3106 57),Z7139,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z680,Z4440,Z680,Z680⟩,⟨Z1502,Z5129,Z1502,Z1502⟩,⟨Z2416,(R (R Z6495 u34 34) u98 98),Z2416,Z2416⟩,⟨(R Z3290 u56 56),Z7519,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4749 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1592 91),Z5354,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2616 u55 55),Z6778,(R Z2616 u55 55),(R Z2616 u55 55)⟩,⟨Z3539,(R (R Z7758 u34 34) u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z180,Z3833,Z180,Z180⟩,⟨Z1107,(R Z4883 u8 8),Z1107,Z1107⟩,⟨(R u101 Z1999 101),Z5677,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2936 121),(R (R Z6998 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4164,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1380 91),Z5029,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),Z6038,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3173,Z7312,Z3173,Z3173⟩⟩,⟨⟨Z717,(R Z4516 u36 36),Z717,Z717⟩,⟨Z1518,Z5162,Z1518,Z1518⟩,⟨(R u44 Z2440 44),(R (R Z6551 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u120 Z3310 120),Z7554,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z914,(R Z4775 u8 8),Z914,Z914⟩,⟨(R u80 Z1642 80),Z5383,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z6839 u34 34) u98 98),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3579,Z7788,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z967 91),(R Z4804 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,Z5462,Z1817,Z1817⟩,⟨Z2693,Z6874,Z2693,Z2693⟩⟩,⟨⟨(R Z272 u38 38),Z3883,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1148,Z4916,Z1148,Z1148⟩,⟨(R u121 Z2093 121),(R Z5762 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2976 121),(R Z7056 u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z565,Z4284,Z565,Z565⟩,⟨(R u27 Z1401 27),Z5076,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2353 u38 38),Z6154,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3207,(R (R Z7361 u34 34) u98 98),Z3207,Z3207⟩⟩,⟨⟨(R u80 Z806 80),Z4604,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1541,Z5205,Z1541,Z1541⟩,⟨(R u57 Z2503 57),Z6617,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3382,(R Z7678 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3746,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,(R Z4840 u8 8),Z1008,Z1008⟩,⟨(R u101 Z1889 101),(R Z5544 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2804 u117 117),Z6927,(R Z2804 u117 117),(R Z2804 u117 117)⟩⟩,⟨⟨Z331,(R Z4024 u8 8),Z331,Z331⟩,⟨(R (R Z1225 u8 8) u56 56),Z4947,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5793,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z3052,(R Z7115 u88 88),Z3052,Z3052⟩⟩,⟨⟨Z657,Z4372,Z657,Z657⟩,⟨(R Z1469 u21 21),Z5108,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2381,Z6398,Z2381,Z2381⟩,⟨Z3267,Z7391,Z3267,Z3267⟩⟩,⟨⟨(R u80 Z822 80),Z4688,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u27 Z1564 27),Z5293,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2582,Z6728,Z2582,Z2582⟩,⟨Z3460,(R (R Z7736 u34 34) u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨(R Z1040 u88 88),(R (R Z4866 u8 8) u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1962 37),(R Z5609 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2899 120),(R Z6976 u88 88),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4104,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1348,Z4997,Z1348,Z1348⟩,⟨(R u44 Z2227 44),Z5986,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z3137 121),Z7144,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4460,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1506,Z5136,Z1506,Z1506⟩,⟨Z2424,Z6510,Z2424,Z2424⟩,⟨(R u120 Z3295 120),(R (R Z7526 u34 34) u98 98),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z883,(R Z4754 u8 8),Z883,Z883⟩,⟨Z1606,Z5366,Z1606,Z1606⟩,⟨(R u119 Z2621 119),Z6798,(R u119 Z2621 119),(R u119 Z2621 119)⟩,⟨Z3548,(R (R Z7763 u34 34) u98 98),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,⟨Z1111,(R Z4888 u8 8),Z1111,Z1111⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5699,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2941 121),Z7004,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z484 10),Z4184,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1384 91),Z5037,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2307 101),(R (R Z6064 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3180,(R (R (R Z7333 u34 34) u88 88) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z739,Z4532,Z739,Z739⟩,⟨Z1524,Z5169,Z1524,Z1524⟩,⟨(R u44 Z2447 44),(R (R Z6558 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3321,(R (R (R Z7633 u34 34) u88 88) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z923,(R Z4781 u8 8),Z923,Z923⟩,⟨(R Z1654 u88 88),Z5397,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 Z2674 120),(R (R Z6844 u34 34) u98 98),(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3595,Z7795,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3604,Z7808,(R u1 Z9 1)⟩,⟨Z929,(R Z4787 u8 8),Z929,Z929⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5409,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2680 120),Z6851,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z190,Z3862,Z190,Z190⟩,⟨(R u85 Z1126 85),(R Z4902 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u120 Z2049 120),(R Z5715 u36 36),(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u57 Z2947 57),Z7011,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4220,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z5049,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),Z6085,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3194,(R Z7340 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u80 Z753 80),(R Z4556 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1530,Z5175,Z1530,Z1530⟩,⟨(R u80 Z2465 80),Z6572,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3352,(R (R (R Z7647 u34 34) u88 88) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z982 91),(R Z4812 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5479,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2758,Z6892,Z2758,Z2758⟩⟩,⟨⟨Z293,(R Z3976 u8 8),Z293,Z293⟩,⟨(R u85 Z1186 85),Z4924,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2112,(R Z5773 u36 36),Z2112,Z2112⟩,⟨(R u121 Z2981 121),(R Z7083 u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4308,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1422 91),Z5085,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2365,Z6262,Z2365,Z2365⟩,⟨(R Z3233 u55 55),Z7369,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u80 Z811 80),Z4628,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1547,Z5244,Z1547,Z1547⟩,⟨Z2548,Z6670,Z2548,Z2548⟩,⟨Z3413,(R (R Z7693 u34 34) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1014,(R (R Z4849 u8 8) u36 36),Z1014,Z1014⟩,⟨(R u101 Z1898 101),Z5579,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 (R u119 Z2842 119) 120),(R (R Z6949 u34 34) u98 98),(R u120 (R u119 Z2842 119) 120),(R u120 (R u119 Z2842 119) 120)⟩⟩,⟨⟨(R Z352 u69 69),(R Z4048 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4980,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2181,Z5829,Z2181,Z2181⟩,⟨Z3089,(R (R Z7129 u34 34) u98 98),Z3089,Z3089⟩⟩,⟨⟨(R Z669 u69 69),Z4404,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1481 85),Z5119,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2401,(R Z6462 u88 88),Z2401,Z2401⟩,⟨Z3276,(R Z7504 u88 88),Z3276,Z3276⟩⟩,⟨⟨(R u80 Z827 80),Z4724,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u27 Z1572 27),Z5321,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2591 u98 98),Z6740,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3489,(R (R Z7743 u34 34) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3811,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4873 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1986 101),Z5650,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2929 57),Z6986,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1357 u74 74),(R Z5014 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2236 44),Z5996,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z3155 u117 117),Z7151,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u80 Z701 80),Z4480,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1511,(R Z5150 u36 36),Z1511,Z1511⟩,⟨Z2432,(R (R Z6538 u34 34) u98 98),Z2432,Z2432⟩,⟨Z3302,Z7534,Z3302,Z3302⟩⟩,⟨⟨Z904,(R Z4759 u8 8),Z904,Z904⟩,⟨Z1624,(R Z5375 u36 36),Z1624,Z1624⟩,⟨(R u119 Z2639 119),(R Z6821 u88 88),(R u119 Z2639 119),(R u119 Z2639 119)⟩,⟨Z3568,Z7773,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7816,(R u65 Z19 65)⟩,⟨Z933,(R Z4793 u8 8),Z933,Z933⟩,⟨(R Z1788 u36 36),Z5432,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 Z2685 120),Z6857,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3873,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1130 85),Z4907,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2055,Z5736,Z2055,Z2055⟩,⟨(R u57 Z2952 57),Z7022,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4256,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1394,Z5066,Z1394,Z1394⟩,⟨Z2329,Z6126,Z2329,Z2329⟩,⟨Z3200,Z7349,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z758 80),(R Z4572 u36 36),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1534,Z5180,Z1534,Z1534⟩,⟨Z2475,Z6586,Z2475,Z2475⟩,⟨Z3359,(R Z7655 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z995,(R Z4826 u8 8),Z995,Z995⟩,⟨(R Z1869 u108 108),Z5508,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6900,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z297 u69 69),(R Z3992 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u119 Z1193 119),Z4931,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u44 Z2129 44),(R Z5778 u36 36),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7089,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z643,(R Z4332 u36 36),Z643,Z643⟩,⟨(R u91 Z1426 91),(R Z5092 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,(R Z6354 u88 88),Z2371,Z2371⟩,⟨(R u119 Z3245 119),Z7374,(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨(R u80 Z815 80),Z4652,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1551,(R Z5270 u36 36),Z1551,Z1551⟩,⟨Z2563,Z6698,Z2563,Z2563⟩,⟨Z3441,Z7699,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3780,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,(R Z4858 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1939 101),Z5591,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 (R u119 Z2886 119) 120),Z6954,(R u120 (R u119 Z2886 119) 120),(R u120 (R u119 Z2886 119) 120)⟩⟩,⟨⟨(R u80 Z384 80),Z4076,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4986,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2217 u108 108),Z5852,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3101 u108 108),(R (R Z7134 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u10 Z677 10),Z4428,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1496,Z5124,Z1496,Z1496⟩,⟨Z2412,(R Z6482 u88 88),Z2412,Z2412⟩,⟨(R Z3285 u56 56),(R (R Z7512 u34 34) u98 98),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4736 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1586 91),(R Z5342 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2597,(R (R Z6769 u34 34) u98 98),Z2597,Z2597⟩,⟨Z3496,(R (R Z7754 u34 34) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z175,Z3817,Z175,Z175⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z4880 u8 8),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u119 (R u101 Z1996 101) 119),(R Z5669 u36 36),(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u121 Z2933 121),(R (R Z6995 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4152 u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1377 27),Z5022,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6018,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3166,(R Z7308 u88 88),Z3166,Z3166⟩⟩,⟨⟨(R u80 Z711 80),Z4504,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1515,(R Z5156 u36 36),Z1515,Z1515⟩,⟨(R u44 Z2436 44),(R (R Z6548 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3306,Z7541,Z3306,Z3306⟩⟩,⟨⟨Z909,(R Z4765 u8 8),Z909,Z909⟩,⟨(R Z1631 u16 16),(R Z5380 u36 36),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2651,Z6830,Z2651,Z2651⟩,⟨Z3575,Z7784,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),(R Z4800 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1813,Z5452,Z1813,Z1813⟩,⟨(R u120 Z2690 120),Z6862,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3879,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1140,Z4912,Z1140,Z1140⟩,⟨(R u57 Z2067 57),(R Z5759 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2973 121),Z7028,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4272,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),Z5072,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2348,(R (R Z6132 u34 34) u98 98),Z2348,Z2348⟩,⟨Z3204,(R (R Z7357 u34 34) u98 98),Z3204,Z3204⟩⟩,⟨⟨Z776,Z4592,Z776,Z776⟩,⟨Z1538,Z5191,Z1538,Z1538⟩,⟨(R Z2482 u108 108),Z6598,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3376,(R Z7664 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,(R Z4837 u8 8),Z1003,Z1003⟩,⟨(R u37 Z1881 37),Z5529,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2793 120),Z6923,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4012 u8 8) u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1206,Z4939,Z1206,Z1206⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5788 u36 36),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7110 u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z651,Z4360,Z651,Z651⟩,⟨(R u91 Z1430 91),Z5103,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,Z6366,Z2378,Z2378⟩,⟨Z3260,Z7385,Z3260,Z3260⟩⟩,⟨⟨(R u80 Z819 80),Z4672,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u27 Z1558 27),Z5282,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2574,(R (R Z6721 u34 34) u98 98),Z2574,Z2574⟩,⟨Z3449,Z7704,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3787,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1036 u88 88),(R (R Z4862 u8 8) u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1958,Z5599,Z1958,Z1958⟩,⟨(R u120 (R u119 Z2891 119) 120),(R (R (R Z6972 u34 34) u88 88) u98 98),(R u120 (R u119 Z2891 119) 120),(R u120 (R u119 Z2891 119) 120)⟩⟩,⟨⟨Z392,Z4092,Z392,Z392⟩,⟨(R u10 Z1324 10),Z4994,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2222,Z5974,Z2222,Z2222⟩,⟨(R u57 Z3112 57),Z7140,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z681,Z4444,Z681,Z681⟩,⟨Z1503,Z5131,Z1503,Z1503⟩,⟨Z2418,(R (R Z6496 u34 34) u98 98),Z2418,Z2418⟩,⟨Z3291,(R (R Z7522 u34 34) u98 98),Z3291,Z3291⟩⟩,⟨⟨(R u65 Z866 65),(R Z4751 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),Z5356,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2618,Z6795,Z2618,Z2618⟩,⟨Z3540,(R (R Z7759 u34 34) u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z181,Z3835,Z181,Z181⟩,⟨Z1108,(R Z4884 u8 8),Z1108,Z1108⟩,⟨(R u119 (R u101 Z2000 101) 119),Z5687,(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,⟨(R u121 Z2937 121),(R (R Z7000 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z480 10),Z4168,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1381 91),Z5030,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),Z6046,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3174,Z7315,Z3174,Z3174⟩⟩,⟨⟨(R Z722 u74 74),Z4520,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1519,Z5163,Z1519,Z1519⟩,⟨(R u44 Z2441 44),(R (R Z6552 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3313,Z7556,Z3313,Z3313⟩⟩,⟨⟨Z918,(R Z4776 u8 8),Z918,Z918⟩,⟨(R u80 Z1644 80),Z5387,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6840 u34 34) u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3589,Z7790,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z970 91),(R Z4806 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1850,Z5463,Z1850,Z1850⟩,⟨Z2697,Z6877,Z2697,Z2697⟩⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,⟨Z1154,Z4918,Z1154,Z1154⟩,⟨(R u121 Z2100 121),(R Z5765 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2977 121),(R (R Z7058 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z579 10),Z4288,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u27 Z1402 27),(R Z5078 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2354 u38 38),Z6166,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3208,Z7362,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z807 80),Z4612,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1543,Z5235,Z1543,Z1543⟩,⟨(R u121 Z2516 121),Z6618,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3384,(R (R Z7688 u34 34) u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3747,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1009,(R Z4842 u8 8),Z1009,Z1009⟩,⟨(R u101 Z1890 101),(R Z5548 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 (R u119 Z2837 119) 120),Z6929,(R u120 (R u119 Z2837 119) 120),(R u120 (R u119 Z2837 119) 120)⟩⟩,⟨⟨Z334,(R Z4028 u8 8),Z334,Z334⟩,⟨(R (R Z1226 u8 8) u56 56),Z4949,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2170,Z5799,Z2170,Z2170⟩,⟨(R u44 Z3066 44),(R (R Z7118 u34 34) u98 98),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z660,Z4380,Z660,Z660⟩,⟨Z1470,Z5112,Z1470,Z1470⟩,⟨Z2382,(R Z6450 u88 88),Z2382,Z2382⟩,⟨Z3268,Z7394,Z3268,Z3268⟩⟩,⟨⟨(R u80 Z823 80),Z4692,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u27 Z1565 27),Z5304,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2585,Z6730,Z2585,Z2585⟩,⟨Z3463,(R (R Z7737 u34 34) u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨(R Z1041 u88 88),(R (R Z4867 u8 8) u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1969 37),(R Z5616 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2902 120),(R Z6977 u88 88),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,⟨Z1351,Z4999,Z1351,Z1351⟩,⟨(R u44 Z2229 44),(R (R Z5989 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3138 121),Z7146,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z691,Z4464,Z691,Z691⟩,⟨Z1507,(R Z5138 u36 36),Z1507,Z1507⟩,⟨Z2427,Z6518,Z2427,Z2427⟩,⟨Z3297,(R (R Z7527 u34 34) u98 98),Z3297,Z3297⟩⟩,⟨⟨Z894,(R Z4755 u8 8),Z894,Z894⟩,⟨Z1608,Z5370,Z1608,Z1608⟩,⟨(R u119 Z2626 119),Z6800,(R u119 Z2626 119),(R u119 Z2626 119)⟩,⟨Z3550,(R (R Z7765 u34 34) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z186,Z3858,Z186,Z186⟩,⟨Z1112,(R Z4891 u8 8),Z1112,Z1112⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5709 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2942 121),Z7005,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z485 10),Z4188,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1385 91),Z5039,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2310 101),Z6066,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3181,(R Z7334 u88 88),Z3181,Z3181⟩⟩,⟨⟨(R Z747 u16 16),Z4536,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1526,Z5170,Z1526,Z1526⟩,⟨Z2449,(R (R Z6560 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3326,(R Z7640 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z924,(R Z4782 u8 8),Z924,Z924⟩,⟨Z1659,Z5398,Z1659,Z1659⟩,⟨Z2675,(R (R Z6845 u34 34) u98 98),Z2675,Z2675⟩,⟨Z3596,Z7803,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32591 ok32591)
